//! One request per TCP connection. See LambdaHost/UefiWire.lean.

// Bound the accumulated header, including the request line and final CRLF,
// by the size of the receive buffer even across fragmented receives.
pub const HEADER_CAP: usize = 16_384;

pub struct Headers {
    bytes: Vec<u8>,
    complete: bool,
    claimed: bool,
}

impl Headers {
    pub fn new() -> Self {
        Self {
            bytes: Vec::with_capacity(HEADER_CAP),
            complete: false,
            claimed: false,
        }
    }

    pub fn reset(&mut self) {
        self.bytes.clear();
        self.complete = false;
        self.claimed = false;
    }

    pub fn receive(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            if self.complete || self.bytes.len() == HEADER_CAP {
                break;
            }
            self.bytes.push(byte);
            // Inspect only the new window, including across fragment boundaries.
            self.complete = self.bytes.ends_with(b"\r\n\r\n");
        }
    }

    // Claim before invoking the application. A blocked socket, later data
    // or a partial response must never cause a second command.
    pub fn claim(&mut self, writable: bool) -> Option<Result<&[u8], ()>> {
        if !writable || self.claimed || (!self.complete && self.bytes.len() < HEADER_CAP) {
            return None;
        }
        self.claimed = true;
        Some(if self.complete {
            Ok(&self.bytes)
        } else {
            Err(())
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fragmented_and_blocked() {
        let mut h = Headers::new();
        let request = b"POST /gate HTTP/1.1\r\n\r\n";
        for byte in request {
            h.receive(&[*byte]);
            assert!(h.claim(false).is_none());
        }
        for _ in 0..100 {
            h.receive(b"ignored\r\n\r\n");
            assert!(h.claim(false).is_none());
        }
        assert_eq!(h.claim(true), Some(Ok(request.as_slice())));
        h.receive(request);
        assert!(h.claim(true).is_none());
        h.reset();
        assert!(h.claim(true).is_none());
        h.receive(request);
        assert_eq!(h.claim(true), Some(Ok(request.as_slice())));
    }

    #[test]
    fn terminator_at_cap_and_one_byte_late() {
        let mut h = Headers::new();
        h.receive(&vec![b'a'; HEADER_CAP - 4]);
        assert!(h.claim(true).is_none());
        h.receive(b"\r\n\r\ntrailing bytes");
        assert_eq!(h.claim(true).unwrap().unwrap().len(), HEADER_CAP);
        h.reset();
        h.receive(&vec![b'a'; HEADER_CAP - 3]);
        h.receive(b"\r\n\r\n");
        assert_eq!(h.bytes.len(), HEADER_CAP);
        assert_eq!(h.claim(true), Some(Err(())));
        assert!(h.claim(true).is_none());
    }
}
