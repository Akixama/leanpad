# LeanPad on Render (or any container host): the Lean server, with the Lean toolchain it checks proofs with.
FROM debian:bookworm-slim

RUN apt-get update \
 && apt-get install -y --no-install-recommends curl ca-certificates git \
 && rm -rf /var/lib/apt/lists/*

# Lean 4.36.0 through elan, the version lean/lean-toolchain names
ENV ELAN_HOME=/opt/elan PATH=/opt/elan/bin:$PATH
RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
  | sh -s -- -y --no-modify-path --default-toolchain leanprover/lean4:v4.36.0

WORKDIR /app
COPY lean lean
COPY onchain/build onchain/build
# mainnet-launch.json is here only once the launch program is on mainnet
COPY onchain/devnet.json onchain/*-launch.json onchain/BoundLaunch.lean onchain/BoundPerp.lean onchain/
COPY static static

# Builds every proof, then the server
RUN cd lean && lake build

# The proof audit, once, here: it needs more memory than a small instance has. It fails the build on any problem.
RUN cd lean && LEAN_PATH=.lake/build/lib/lean lean --run Audit.lean > .lake/audit.json

ENV BOUND_HOST=0.0.0.0 PORT=10000
EXPOSE 10000
CMD ["sh", "-c", "BOUND_LEAN=$(elan which lean) exec lean/.lake/build/bin/bound"]
