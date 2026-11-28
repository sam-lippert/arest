# One app's store served over HTTP: lambda (the entry and its parts), the kernel, and the JS host, which is Bun and
# nothing else. The store is not in the image; it is mounted at /store, a directory holding the store.db the app's check
# wrote, so the image is the same for every app and carries no app's data.
#
#   docker build -t arest .
#   docker run --rm -p 8080:8080 -v <store directory>:/store arest
#
# The served store answers its addresses at http://localhost:8080/ (GET / and GET /<collection>, as the host serves them).
FROM oven/bun:1.4.5

WORKDIR /arest
COPY arest kernel ./
COPY lambda ./lambda
COPY tools/js-runner/arest.js tools/js-runner/registrations.js tools/js-runner/serve.js tools/js-runner/package.json ./tools/js-runner/

ENV AREST_HTTP_HOST=0.0.0.0
EXPOSE 8080
VOLUME /store
CMD ["bun", "tools/js-runner/serve.js", "/store", "--http", "8080"]
