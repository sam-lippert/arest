"""A host's answers to the case table against the golden.

    python tools/cases-check.py <expected-cases.tsv> <answers>     prints: <cases> <same as the golden> <refused>

The golden holds each answer as a JSON string literal; a host's law run (AREST_CASES) writes each as A("...") in the
dump's one spelling. Each is read back to its text and compared exactly. The names of the rows that differ are
written to <answers>.diff, one a line with the golden's answer and the host's.
"""
import json
import sys

ESC = {"\\": "\\", '"': '"', "n": "\n", "r": "\r", "t": "\t"}


def unspell(s):
    if not (s.startswith('A("') and s.endswith('")')):
        raise ValueError("not A(...): " + s[:60])
    s, out, i = s[3:-2], [], 0
    while i < len(s):
        if s[i] == "\\":
            out.append(ESC[s[i + 1]])
            i += 2
        else:
            out.append(s[i])
            i += 1
    return "".join(out)


def rows(path, read):
    out = {}
    for line in open(path, encoding="utf-8", newline="\n"):
        line = line.rstrip("\n")
        if "\t" in line:
            k, v = line.split("\t", 1)
            out[k] = read(v)
    return out


def main(golden_path, answers_path):
    golden = rows(golden_path, lambda v: json.loads(v.strip()))
    got = rows(answers_path, unspell)
    differ = [k for k in golden if got.get(k) != golden[k]]
    with open(answers_path + ".diff", "w", encoding="utf-8", newline="\n") as f:
        for k in differ:
            f.write("%s\t%s\t%s\n" % (k, json.dumps(golden[k]), json.dumps(got.get(k))))
    print(len(golden), len(golden) - len(differ), sum(1 for v in got.values() if v == "<refused>"))
    return 0 if not differ else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2]))
