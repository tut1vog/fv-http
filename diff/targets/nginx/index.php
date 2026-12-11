<?php
// Garden-style JSON echo behind nginx + php-fpm (written for fv-http).
$h = [];
foreach (getallheaders() as $k => $v) { $h[] = [base64_encode($k), base64_encode($v)]; }
echo json_encode([
  "headers" => $h,
  "body" => base64_encode(file_get_contents("php://input")),
  "method" => base64_encode($_SERVER["REQUEST_METHOD"]),
  "uri" => base64_encode($_SERVER["REQUEST_URI"]),
  "version" => base64_encode($_SERVER["SERVER_PROTOCOL"]),
]);
