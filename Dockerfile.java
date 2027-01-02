# One app's store served by the core on the Java host: as Dockerfile, with the host compiled from source in a JDK stage and
# run on a JRE. The store is not in the image. It is mounted at /store, a directory `java Compile` wrote. The two jars
# the Java runner's README names stand in tools/lib.
#
#   docker build -f Dockerfile.java -t arest-java .
#   docker run --rm --network host -e AREST_LOGIN=<caller> -v <store directory>:/store arest-java
#
# The host listens on loopback alone, so it takes the machine's own network: http://localhost:8080/.
FROM eclipse-temurin:21-jdk AS build
WORKDIR /arest/tools
COPY tools/lib ./lib
COPY tools/java-runner ./java-runner
RUN cd java-runner && javac -nowarn -encoding UTF-8 -cp "../lib/sqlite-jdbc.jar:../lib/slf4j-api.jar:." Host.java

FROM eclipse-temurin:21-jre
WORKDIR /arest
COPY lambda/base lambda/sqlite ./lambda/
COPY --from=build /arest/tools/lib/sqlite-jdbc.jar /arest/tools/lib/slf4j-api.jar ./tools/lib/
COPY --from=build /arest/tools/java-runner/*.class /arest/tools/java-runner/browser.html /arest/tools/java-runner/resource-client.mjs ./tools/java-runner/

VOLUME /store
WORKDIR /arest/tools/java-runner
CMD ["java", "-Xss512m", "-Xmx2g", "-Dfile.encoding=UTF-8", "-Dstdout.encoding=UTF-8", "-cp", "../lib/sqlite-jdbc.jar:../lib/slf4j-api.jar:.", "Host", "/store", "--http", "8080"]
