#!/usr/bin/env bash
# Start the local differential targets on 127.0.0.1.  Expects:
#   NGINX_PREFIX  an nginx install prefix (default /tmp/targets/nginx-inst)
#   the fv-http tree built with `dune build` (for fvh_server)
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$here/.."
NGINX_PREFIX="${NGINX_PREFIX:-/tmp/targets/nginx-inst}"
run() { nohup "$@" >/dev/null 2>&1 & }

run "$root/_build/default/garden/fvh_server.exe" 8001 strict
run "$root/_build/default/garden/fvh_server.exe" 8002 lenient
sed -e "s|DOCROOT|$here/targets/nginx|g" -e "s|NGINX_PREFIX|$NGINX_PREFIX|g" \
  "$here/targets/nginx/nginx.conf" > /tmp/fvh-nginx.conf
php_fpm=$(ls /usr/sbin/php-fpm* | head -1)
cat > /tmp/fvh-php-fpm.conf <<CONF
[global]
error_log = /dev/null
[www]
user = nobody
listen = 127.0.0.1:9000
pm = static
pm.max_children = 4
CONF
run "$php_fpm" -F -R -y /tmp/fvh-php-fpm.conf
run "$NGINX_PREFIX/sbin/nginx" -c /tmp/fvh-nginx.conf
run node "$here/targets/node/server.js" 8011
run "${GO_ECHO:-/tmp/targets/go-echo}" 8012
run "$here/targets/hyper/target/release/hyper-echo" 8013
# gthread keeps connections alive; the sync worker closes after every request
run gunicorn --chdir "$here/targets/gunicorn" -b 127.0.0.1:8014 -w 1 -k gthread --threads 2 --keep-alive 5 app:app
sleep 2
