# One app's store served over HTTP by the Java host: the same image as Dockerfile with the host compiled from source in a
# JDK stage and run on a JRE. The store is not in the image; it is mounted at /store, a directory holding the store.db
# the app's check wrote.
#
#   docker build -f Dockerfile.java -t arest-java .
#   docker run --rm -p 8080:8080 -v <store directory>:/store arest-java
FROM eclipse-temurin:21-jdk AS build
WORKDIR /arest/tools
COPY tools/lib ./lib
COPY tools/java-runner ./java-runner
RUN cd java-runner && javac -nowarn -encoding UTF-8 -cp "../lib/junit-platform-console-standalone.jar:../lib/sqlite-jdbc.jar:../lib/slf4j-api.jar:." *.java

FROM eclipse-temurin:21-jre
WORKDIR /arest
COPY arest kernel ./
COPY lambda ./lambda
COPY --from=build /arest/tools/lib/sqlite-jdbc.jar /arest/tools/lib/slf4j-api.jar ./tools/lib/
COPY --from=build /arest/tools/java-runner/*.class ./tools/java-runner/

ENV AREST_HTTP_HOST=0.0.0.0
EXPOSE 8080
VOLUME /store
WORKDIR /arest/tools/java-runner
CMD ["java", "-Xss512m", "-Xmx2g", "-Dfile.encoding=UTF-8", "-Dstdout.encoding=UTF-8", "-cp", "../lib/sqlite-jdbc.jar:../lib/slf4j-api.jar:.", "Serve", "/store", "--http", "8080"]
