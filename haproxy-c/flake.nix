{
  description = "fv-http haproxy-c: VST proofs of HAProxy C code (Rocq 9.1.1, VST 2.17, CompCert 3.18)";
  inputs.nixpkgs.url = "https://releases.nixos.org/nixpkgs/nixpkgs-27.05pre1138872.9215894a320d/nixexprs.tar.xz";
  outputs = { self, nixpkgs }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "x86_64-darwin" "aarch64-darwin" ];
      forAll = f: nixpkgs.lib.genAttrs systems (s: f nixpkgs.legacyPackages.${s});
    in {
      devShells = forAll (pkgs: let
        # The CompCert patch is fetched from github.com/AbsInt/CompCert/commit/...patch,
        # which this environment cannot reach; the same commit, exported with
        # git format-patch, is vendored here.
        cp = pkgs.coqPackages_9_1.overrideScope (self: super: {
          compcert = super.compcert.overrideAttrs (o: { patches = [ ./compcert-8135de0.patch ]; });
        });
      in {
        default = pkgs.mkShell {
          packages = [ cp.coq cp.stdlib cp.flocq cp.compcert cp.VST pkgs.gnumake pkgs.gcc ];
        };
      });
    };
}
