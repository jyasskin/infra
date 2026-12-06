SHELL=/bin/bash -o pipefail
.PHONY: local remote deploy

remote: infra.bs
	@ (HTTP_STATUS=$$(curl https://www.w3.org/publications/spec-generator/ \
	                       --output infra.html \
	                       --write-out "%{http_code}" \
	                       --header "Accept: text/plain, text/html" \
	                       -F die-on=warning \
	                       -F md-Text-Macro="COMMIT-SHA LOCAL COPY" \
	                       -F file=@infra.bs \
	                       -F type=bikeshed-spec \
	                       -F output=html) && \
	[[ "$$HTTP_STATUS" -eq "200" ]]) || ( \
		echo ""; cat infra.html; echo ""; \
		rm -f infra.html; \
		exit 22 \
	);

local: infra.bs
	bikeshed spec infra.bs infra.html --md-Text-Macro="COMMIT-SHA LOCAL-COPY"

deploy: infra.bs
	curl --remote-name --fail https://resources.whatwg.org/build/deploy.sh
	bash ./deploy.sh

LAKE ?= lake
BIKESHED ?= bikeshed
BIKESHED2LEAN ?= bikeshed2lean
GENERATED ?= lean/Infra/Generated.lean
MANIFEST ?= lean/infra.lean-manifest.json
CHALLENGE ?= lean/Infra/Challenge.lean
COMPARATOR_CONFIG ?= lean/comparator.json
COMPARATOR_FLAGS ?=

.PHONY: generate check-generated verify-proof check
generate: infra.bs
	$(BIKESHED2LEAN) \
		--input infra.bs \
		--output $(GENERATED) \
		--manifest-out $(MANIFEST) \
		--challenge-out $(CHALLENGE) \
		--comparator-out $(COMPARATOR_CONFIG) \
		--text-macro "COMMIT-SHA LOCAL-COPY"

check-generated: infra.bs
	$(BIKESHED2LEAN) \
		--input infra.bs \
		--output $(GENERATED) \
		--manifest-out $(MANIFEST) \
		--challenge-out $(CHALLENGE) \
		--comparator-out $(COMPARATOR_CONFIG) \
		--text-macro "COMMIT-SHA LOCAL-COPY" \
		--check

verify-proof: check-generated
	$(LAKE) --dir lean build 2>&1 | tee /tmp/infra-lake-build.log && ! grep -E '^warning: (Infra/|Infra\.lean|InfraTests\.lean)' /tmp/infra-lake-build.log && rm -f /tmp/infra-lake-build.log
	cd lean && $(LAKE) comparator $(COMPARATOR_FLAGS)
	$(LAKE) --dir lean exe infra_tests
	! grep -rnE '\b(sorry|admit|native_decide|partial)\b' --exclude='Challenge.lean' lean/Infra/ lean/Infra.lean lean/InfraTests.lean
	$(BIKESHED) --no-update --die-on warning --print plain spec infra.bs /tmp/infra-verify-proof.html --md-Text-Macro="COMMIT-SHA LOCAL-COPY" && rm -f /tmp/infra-verify-proof.html

check: verify-proof
