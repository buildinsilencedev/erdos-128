#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")" && pwd)
destination=$1
mkdir -p -- "$destination"
while IFS=$'\t' read -r name url revision; do
    checkout="$destination/$name"
    mkdir -- "$checkout"
    git -C "$checkout" init --quiet
    git -C "$checkout" remote add origin "$url"
    git -C "$checkout" fetch --quiet --depth=1 origin "$revision"
    git -C "$checkout" checkout --quiet --detach FETCH_HEAD
    test "$(git -C "$checkout" rev-parse HEAD)" = "$revision"
    printf '%s %s\n' "$name" "$revision"
done < "$root/dependency-pins.tsv"
