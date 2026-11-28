"""The OpenAPI target held to one output and to its consumers.

    python tools/openapi-check.py <host>.openapi.json ...

Every host's program answers the address `openapi` with the store's OpenAPI document; this prints whether the hosts
gave one byte string, and of that document: whether it validates as OpenAPI 3.1 (openapi-spec-validator, where it can
be imported; OAS_PYTHON names a Python that has it), whether every $ref resolves, whether every path parameter is
declared and every operationId distinct, and what the UI consumer (apps/ui.do) reads of it, which is reported and does
not fail the row: a schema in components.schemas for each collection, and path keys of the form /arest/{slug}.
Exit 0 when the hosts agree and the document is valid.
"""
import json
import os
import re
import subprocess
import sys


def refs(x, out):
    if isinstance(x, dict):
        for k, v in x.items():
            if k == "$ref" and isinstance(v, str):
                out.append(v)
            else:
                refs(v, out)
    elif isinstance(x, list):
        for v in x:
            refs(v, out)
    return out


def resolve(doc, ref):
    if not ref.startswith("#/"):
        return False
    node = doc
    for part in ref[2:].split("/"):
        part = part.replace("~1", "/").replace("~0", "~")
        if not isinstance(node, dict) or part not in node:
            return False
        node = node[part]
    return True


def validator(path):
    """OpenAPI 3.1 validation, in this Python or the one OAS_PYTHON names."""
    try:
        from openapi_spec_validator import validate
        from openapi_spec_validator.readers import read_from_filename
    except ImportError:
        py = os.environ.get("OAS_PYTHON")
        if not py:
            return "not checked (no openapi-spec-validator; set OAS_PYTHON)"
        r = subprocess.run([py, "-c", "import sys\nfrom openapi_spec_validator import validate\n"
                            "from openapi_spec_validator.readers import read_from_filename\n"
                            "d, _ = read_from_filename(sys.argv[1])\nvalidate(d)\nprint('valid')", path],
                           capture_output=True, text=True)
        return "valid" if r.returncode == 0 else "INVALID: " + (r.stderr.strip().splitlines() or ["?"])[-1][:300]
    try:
        d, _ = read_from_filename(path)
        validate(d)
        return "valid"
    except Exception as e:
        return "INVALID: " + str(e).splitlines()[0][:300]


def main(paths):
    blobs = {p: open(p, "rb").read() for p in paths}
    first = paths[0]
    differ = [p for p in paths if blobs[p] != blobs[first]]
    print("hosts: %d, %s" % (len(paths), "one document" if not differ else "DIFFER: " + ", ".join(
        os.path.basename(p) for p in differ) + " from " + os.path.basename(first)))
    # an object with two members of one name passes every validator, which parses first and keeps the last of them
    duplicates = []

    def pairs(items):
        seen = set()
        for k, _ in items:
            if k in seen:
                duplicates.append(k)
            seen.add(k)
        return dict(items)

    doc = json.loads(blobs[first], object_pairs_hook=pairs)
    schemas = doc.get("components", {}).get("schemas", {})
    allrefs = refs(doc, [])
    dangling = sorted({r for r in allrefs if not resolve(doc, r)})
    ops, undeclared = [], []
    for path, item in doc.get("paths", {}).items():
        names = set(re.findall(r"\{([^}]+)\}", path))
        for method, op in item.items():
            if not isinstance(op, dict) or method == "parameters":
                continue
            ops.append(op.get("operationId"))
            declared = {p.get("name") for p in op.get("parameters", []) + item.get("parameters", [])
                        if isinstance(p, dict) and p.get("in") == "path"}
            if names - declared:
                undeclared.append("%s %s: %s" % (method, path, ", ".join(sorted(names - declared))))
    dup = sorted({o for o in ops if o is not None and ops.count(o) > 1})
    valid = validator(first)
    print("document: %d bytes, %d schemas, %d paths, %d operations, %d $refs" % (
        len(blobs[first]), len(schemas), len(doc.get("paths", {})), len(ops), len(allrefs)))
    print("openapi 3.1: " + valid)
    print("$refs that resolve: %s" % ("all" if not dangling else "NOT " + ", ".join(dangling[:5])))
    print("path parameters declared: %s" % ("all" if not undeclared else "NOT " + "; ".join(undeclared[:5])))
    print("operationIds distinct: %s" % ("yes" if not dup else "NO: " + ", ".join(dup[:5])))
    print("object members distinct: %s" % ("yes" if not duplicates else "NO: %d repeated, %s" % (
        len(duplicates), ", ".join(sorted(set(duplicates))[:5]))))
    under = [p for p in doc.get("paths", {}) if re.fullmatch(r"/arest/[a-z0-9-]+", p)]
    print("ui.do reads (reported): %d of %d path keys of the form /arest/{slug}; %d component schemas" % (
        len(under), len(doc.get("paths", {})), len(schemas)))
    ok = not differ and valid == "valid" and not dangling and not undeclared and not dup and not duplicates
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
