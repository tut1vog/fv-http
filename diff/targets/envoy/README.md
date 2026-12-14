# Envoy differential target

`diff/envoy.py` drives the official `envoy` binary (v1.40.2) as a reverse
proxy with `envoy.yaml` and this capturing `upstream.py`.

```sh
python3 upstream.py 10001 &
envoy -c envoy.yaml --log-level warn &            # listens on 127.0.0.1:10000
# fvh_server for spec envoy_profile, one per worker port:
for p in 8016 8017 8018 8019 8020 8021 8022 8023; do
  _build/default/garden/fvh_server.exe $p envoy & done
python3 ../../envoy.py --n 1000 --seed 1
```

The upstream echoes each forwarded request as Garden JSON, so the client-side
response stream is exactly the request stream Envoy framed.  `envoy.py`
compares that against `spec envoy_profile` and triages every divergence to a
row of `docs/envoy-profile.md`.
