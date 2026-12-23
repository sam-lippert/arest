# Makefile for the Foundry contracts project.
#
# The source of truth is readings/*.md. Everything under src/ and
# script/Deploy.s.sol is generated. `make gen` compiles the readings as an
# app is compiled, which leaves a store, then asks that store for the
# contracts (solidity <Object Type...>) and the Foundry script that makes
# them (solidity-deploy <Object Type...>). ../lambda/solidity defines both
# verbs, and any host answers them. With no object types named, every
# machine in the store is answered, the metamodel's own included, so OBJECTS
# names the fixture's. Edit readings, run `make gen`, commit the regenerated
# Solidity.
#
# Build the census and the Java host first (tools/java-runner/README.md).
#
# Readings directory defaults to ./readings. Override for your own domain:
#
#   make gen READINGS=../my-app/readings
#   make test
#   make deploy-local

READINGS ?= readings
ROOT    := $(abspath $(CURDIR)/..)
SEP     := $(if $(filter Windows_NT,$(OS)),;,:)
JAVA    ?= java -Xss512m -Xmx4g -cp "$(ROOT)/tools/java-runner$(SEP)$(ROOT)/tools/lib/sqlite-jdbc.jar$(SEP)$(ROOT)/tools/lib/slf4j-api.jar"
# any host serves the store: java, js, cs, rust and wasm answer alike
HOST    ?= $(JAVA) Host
STORE   ?= $(CURDIR)/.store
OBJECTS ?= Order
comma   := ,
space   := $(subst ,, )
ARGS    := {"args":[$(if $(strip $(OBJECTS)),"$(subst $(space),"$(comma)",$(strip $(OBJECTS)))")]}
ASK     := AREST_BASE=$(ROOT)/lambda/solidity $(HOST) $(STORE)/db --call
# a verb's answer is JSON, here one text
TEXT    := python -c 'import json, sys; sys.stdout.reconfigure(newline="\n"); print(json.load(sys.stdin))'

.PHONY: gen gen-store gen-contracts gen-deploy build test anvil deploy-local deploy-sepolia deploy clean help

gen: gen-contracts gen-deploy ## Regenerate Solidity + deploy script from readings/
	@echo "Regenerated src/Generated.sol and script/Deploy.s.sol from $(READINGS)"

gen-store: ## Compile readings/ into a store
	rm -rf $(STORE) && mkdir -p $(STORE)/pkg/readings
	cp $(CURDIR)/$(READINGS)/*.md $(STORE)/pkg/readings/
	printf '{ "name": "contracts-readings", "version": "0.0.0", "private": true }\n' > $(STORE)/pkg/package.json
	$(JAVA) Compile $(STORE)/pkg $(STORE)/db

gen-contracts: gen-store ## Regenerate src/Generated.sol only
	$(ASK) solidity '$(ARGS)' > $(STORE)/contracts.json
	$(TEXT) < $(STORE)/contracts.json > $(CURDIR)/src/Generated.sol

gen-deploy: gen-store ## Regenerate script/Deploy.s.sol only
	$(ASK) solidity-deploy '$(ARGS)' > $(STORE)/deploy.json
	$(TEXT) < $(STORE)/deploy.json > $(CURDIR)/script/Deploy.s.sol

build: ## forge build
	forge build

test: build ## forge test -vv
	forge test -vv

anvil: ## Start a local Anvil chain on :8545
	anvil

# Anvil's well-known first account. Funded with 10k ETH on local chains.
ANVIL_KEY := 0xac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80

deploy-local: build ## Deploy every user contract to local Anvil
	@echo "Make sure 'make anvil' is running in another terminal."
	forge script script/Deploy.s.sol \
		--rpc-url http://localhost:8545 \
		--private-key $(ANVIL_KEY) \
		--broadcast

deploy-sepolia: build ## Deploy to Sepolia testnet (env: SEPOLIA_RPC_URL, PRIVATE_KEY)
	forge script script/Deploy.s.sol \
		--rpc-url $${SEPOLIA_RPC_URL} \
		--private-key $${PRIVATE_KEY} \
		--broadcast \
		--verify

deploy-optimism: build ## Deploy to Optimism mainnet (env: OPTIMISM_RPC_URL, PRIVATE_KEY)
	forge script script/Deploy.s.sol \
		--rpc-url $${OPTIMISM_RPC_URL} \
		--private-key $${PRIVATE_KEY} \
		--broadcast \
		--verify

deploy-arbitrum: build ## Deploy to Arbitrum One (env: ARBITRUM_RPC_URL, PRIVATE_KEY)
	forge script script/Deploy.s.sol \
		--rpc-url $${ARBITRUM_RPC_URL} \
		--private-key $${PRIVATE_KEY} \
		--broadcast \
		--verify

deploy-polygon: build ## Deploy to Polygon PoS (env: POLYGON_RPC_URL, PRIVATE_KEY)
	forge script script/Deploy.s.sol \
		--rpc-url $${POLYGON_RPC_URL} \
		--private-key $${PRIVATE_KEY} \
		--broadcast \
		--verify

deploy-linea: build ## Deploy to Linea (env: LINEA_RPC_URL, PRIVATE_KEY)
	forge script script/Deploy.s.sol \
		--rpc-url $${LINEA_RPC_URL} \
		--private-key $${PRIVATE_KEY} \
		--broadcast \
		--verify

deploy-zksync: build ## Deploy to zkSync Era (env: ZKSYNC_RPC_URL, PRIVATE_KEY)
	forge script script/Deploy.s.sol \
		--rpc-url $${ZKSYNC_RPC_URL} \
		--private-key $${PRIVATE_KEY} \
		--broadcast \
		--verify

deploy: build ## Deploy to an arbitrary chain (env: RPC_URL, PRIVATE_KEY)
	forge script script/Deploy.s.sol \
		--rpc-url $${RPC_URL} \
		--private-key $${PRIVATE_KEY} \
		--broadcast

clean: ## Remove Foundry build artifacts
	forge clean

help: ## Show this help
	@grep -E '^[a-zA-Z_-]+:.*?## .*$$' $(MAKEFILE_LIST) | awk 'BEGIN {FS = ":.*?## "}; {printf "  %-18s %s\n", $$1, $$2}'
