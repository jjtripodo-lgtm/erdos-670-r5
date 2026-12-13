# Lake build for the five-dimensional grid results

Run from the lean directory with the toolchain in lean-toolchain.

```sh
sha256sum -c SOURCE-SHA256SUMS.txt
lake build R5PublicStatement
lake env lean --trust=0 R5PublicStatement.lean
```

The Lake library explicitly lists all 65 original modules. The manifest pins Mathlib to 0ed37c9258f123a2c76a2175596f75c2bd50f941 and carries over its locked dependencies. The existing verify.sh workflow remains available.

The target declarations are Erdos670.R5Clipped.r5_public_grid_million and Erdos670.R5Clipped.r5_public_grid_27. Their respective diameter coefficients are 0.85369 and 0.996. The sharper 0.85182 coefficient has a separate written proof.
