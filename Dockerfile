# One app's store served by the core on the JavaScript host, which is Bun and nothing else. The store is not in the image.
# It is mounted at /store, a directory `java Compile` wrote (store.db and app.lam), so the image is the same for every
# app and carries no app's data.
#
#   docker build -t arest .
#   docker run --rm --network host -e AREST_LOGIN=<caller> -v <store directory>:/store arest
#   docker run --rm -i -e AREST_LOGIN=<caller> -v <store directory>:/store arest bun tools/js-runner/host.js /store
#
# The first run serves HTTP at http://localhost:8080/. The host listens on loopback alone and answers no other site's
# requests, so it takes the machine's own network and a published port does not reach it. The second run is MCP on stdio.
FROM oven/bun:1.4.5

WORKDIR /arest
COPY lambda/base lambda/sqlite ./lambda/
COPY tools/js-runner/*.js tools/js-runner/package.json ./tools/js-runner/
COPY tools/java-runner/browser.html tools/java-runner/resource-client.mjs ./tools/java-runner/

VOLUME /store
CMD ["bun", "tools/js-runner/host.js", "/store", "--http", "8080"]
