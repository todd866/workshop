# many starts for each supply: many.sh n w dt outdir [T [1]]   (T: length, 400 if not given; 1: the supply is energy)
mkdir -p $4; for t in 1e6 2e6 3e6 4e6 5e6 6e6 7e6 8e6 9e6 1.1e7 1.2e7 1.3e7; do for S in 1 2 4 8 16 32 64 128 256; do echo "$S $t"; done; done |
  xargs -P 8 -L 1 sh -c './programs '$1' $0 '${5:-400}' '$2' $1 '$3' '$6' > '$4'/S$0-t$1.txt'
