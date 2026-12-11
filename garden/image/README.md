# fvh: the spec as an HTTP Garden origin

`fvh_server` runs the OCaml extracted from the Rocq spec as a Garden-style
origin: every request it frames is answered with `200` and the usual Garden
JSON echo (base64 `headers`, `body`, `method`, `uri`, `version`); a request the
spec rejects gets the spec's status and the connection is closed.

## Adding it to a Garden checkout

```sh
dune build                     # at the fv-http root
garden/image/vendor.sh         # copies the extracted parser into src/
cp -r garden/image  <http-garden>/images/fvh
```

Then add to `<http-garden>/docker-compose.yml`, under `services:`

```yaml
  fvh_strict:
    build:
      context: ./images/fvh
      args:
        PROFILE: strict
    x-props:
      role: origin
  fvh_lenient:
    build:
      context: ./images/fvh
      args:
        PROFILE: lenient
    x-props:
      role: origin
```

and to `quirks.yml` (the spec drops nothing and joins nothing; it answers
HTTP/1.0 without a Host):

```yaml
fvh_strict:
fvh_lenient:
```

Build and start with the Garden's own tooling (`docker compose build fvh_strict
fvh_lenient && docker compose up -d fvh_strict fvh_lenient`), then compare them
with any other origin, for example `grid` in the Garden REPL.

The image has not been built in CI (no Docker there); the build line in the
Dockerfile is the one `diff/` checks locally with `ocamlfind`.
