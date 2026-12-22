//! One request per TCP connection: its head, bounded, and the body its Content-Length says, bounded too. See
//! LambdaHost/UefiWire.lean.

/// The most a head may take, the request line and the final CRLF included, across fragmented receives.
pub const HEAD_CAP: usize = 16_384;
/// The most a body may take.
pub const BODY_CAP: usize = 1 << 20;

pub struct Framed {
    head: Vec<u8>,
    body: Vec<u8>,
    // the body's length, once the head is complete and says one that may be had
    length: Option<Result<usize, u16>>,
    claimed: bool,
}

impl Default for Framed { fn default() -> Self { Self::new() } }

impl Framed {
    pub fn new() -> Self { Self { head: Vec::with_capacity(HEAD_CAP), body: Vec::new(), length: None, claimed: false } }

    pub fn reset(&mut self) { *self = Self::new(); }

    pub fn receive(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            match self.length {
                None if self.head.len() < HEAD_CAP => {
                    self.head.push(byte);
                    // Inspect only the new window, including across fragment boundaries.
                    if self.head.ends_with(b"\r\n\r\n") { self.length = Some(length(&self.head)); }
                }
                Some(Ok(n)) if self.body.len() < n => self.body.push(byte),
                _ => break,
            }
        }
    }

    /// The request, once: the head and the body, or the status that refuses it. Claim before invoking the application.
    /// A blocked socket, later data or a partial response must never cause a second command.
    pub fn claim(&mut self, writable: bool) -> Option<Result<(&[u8], &[u8]), u16>> {
        if !writable || self.claimed { return None; }
        let r = match self.length {
            Some(Ok(n)) if self.body.len() == n => Ok(()),
            Some(Err(status)) => Err(status),
            None if self.head.len() == HEAD_CAP => Err(431),
            _ => return None,
        };
        self.claimed = true;
        Some(r.map(|_| (self.head.as_slice(), self.body.as_slice())))
    }
}

// A body whose length is not said once, plainly, is refused: nothing else says where it ends.
fn length(head: &[u8]) -> Result<usize, u16> {
    let text = String::from_utf8_lossy(head);
    let named = |n: &str| text.split("\r\n").skip(1).filter_map(|l| l.split_once(':'))
        .filter(|(k, _)| k.trim().eq_ignore_ascii_case(n)).map(|(_, v)| v.trim().to_string()).collect::<Vec<_>>();
    if !named("transfer-encoding").is_empty() { return Err(411); }
    match named("content-length").as_slice() {
        [] => Ok(0),
        [n] if !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) => n.parse::<usize>().ok().filter(|n| *n <= BODY_CAP).ok_or(413),
        _ => Err(400),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fragmented_and_blocked() {
        let mut h = Framed::new();
        let (head, body) = (b"POST /submit HTTP/1.1\r\nContent-Length: 4\r\n\r\n", b"[1]\n");
        for byte in head.iter().chain(body) {
            assert!(h.claim(true).is_none());
            h.receive(&[*byte]);
            assert!(h.claim(false).is_none());
        }
        for _ in 0..100 { h.receive(b"ignored\r\n\r\n"); }
        assert_eq!(h.claim(true), Some(Ok((head.as_slice(), body.as_slice()))));
        h.receive(head);
        assert!(h.claim(true).is_none());
        h.reset();
        assert!(h.claim(true).is_none());
        h.receive(b"GET / HTTP/1.1\r\n\r\n");
        assert_eq!(h.claim(true), Some(Ok((b"GET / HTTP/1.1\r\n\r\n".as_slice(), b"".as_slice()))));
    }

    #[test]
    fn head_at_cap_and_one_byte_late() {
        let mut h = Framed::new();
        h.receive(&vec![b'a'; HEAD_CAP - 4]);
        assert!(h.claim(true).is_none());
        h.receive(b"\r\n\r\ntrailing bytes");
        assert_eq!(h.claim(true).unwrap().unwrap().0.len(), HEAD_CAP);
        h.reset();
        h.receive(&vec![b'a'; HEAD_CAP - 3]);
        h.receive(b"\r\n\r\n");
        assert_eq!(h.head.len(), HEAD_CAP);
        assert_eq!(h.claim(true), Some(Err(431)));
        assert!(h.claim(true).is_none());
    }

    #[test]
    fn lengths_refused() {
        for (said, status) in [("Content-Length: 1048577", 413), ("Content-Length: 4\r\nContent-Length: 5", 400),
            ("Content-Length: -1", 400), ("Content-Length: +1", 400), ("Transfer-Encoding: chunked", 411)] {
            let mut h = Framed::new();
            h.receive(format!("POST / HTTP/1.1\r\n{}\r\n\r\n", said).as_bytes());
            assert_eq!(h.claim(true), Some(Err(status)), "{}", said);
        }
    }
}
