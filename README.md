# Théorie

A Lean 4 formalization of the mathematics of squared rectangles, electrical networks, graph theory and related algebraic structures.

## Scientific objectives

Théorie develops a reusable mathematical framework for the study of rectangles and squares tiled by squares, particularly tilings with pairwise distinct side lengths. It connects geometry, electrical network theory, graph theory, algebra, arithmetic and matroid theory, building on Mathlib.

The long-term objectives are a general structural correspondence between square tilings and marked electrical maps, and a formally certified classification of perfect simple primitive square tilings. Neither objective has yet been achieved in its full generality.

## Mathematical results

- **Square tilings:** area identities, rational commensurability, primitive normalization, finiteness at fixed order modulo equivalence, and criteria for simplicity.
- **Existence and orders:** minimum nontrivial perfect order nine; certified simple perfect primitive tilings of a 32 × 33 rectangle and a 112 × 112 square. Existence results for prescribed positive rational aspect ratios, including finite avoidance of square sizes.
- **Electrical networks:** incidence matrices, Laplacians, Kirchhoff laws, Dirichlet and Thomson principles, effective resistance, reciprocity, transfer coefficients and Rayleigh monotonicity under the appropriate hypotheses.
- **Graph theory and duality:** cycle and cut spaces, spanning trees and forests, graphic matroids, critical groups, algebraic duality, rotation systems and partial geometric reconstruction.
- **Weighted matrix-tree theory:** principal and arbitrary minors, doubly rooted spanning forests and signed incidence determinants. The general weighted all-minors theorem for undirected networks holds over arbitrary commutative rings, without positivity, connectivity or invertibility assumptions.
- **Transfer-current theory:** Burton–Pemantle determinant identities, multivariate polynomial proofs, mixed inclusion and exclusion prescriptions, and structural consequences for spanning trees.
- **Integral graphic lattices:** fundamental bases, Gram matrices, intrinsic covolumes, signed circuits and cocircuits, conformal decompositions, indecomposability results, intrinsic dual lattices, discriminant groups and their bilinear pairings.

## Scope and limitations

The exact statements, hypotheses and proofs are given in the Lean sources. Totalized algebraic constructions are distinguished from their physical interpretations. Algebraic duality does not by itself establish geometric realizability.

The general drawing-to-map correspondence, unrestricted reconstruction, classification of simple perfect tilings, and minimality or uniqueness of the certified 112 × 112 square are not established. Existence at a prescribed aspect ratio does not imply a classification of orders or simplicity.

## Latest scientific developments

The intrinsic Voronoi cells of integral Euclidean lattices are studied through finite halfspace descriptions, convexity, central symmetry, boundedness and facets. Relevant vectors are characterized by the unique pair of opposite shortest representatives in their parity class. For graphic cycle and cut lattices, they correspond exactly to signed circuits and signed bonds, respectively. Integral lattice isometries extend to real linear isometries transporting the cells, relevant vectors and facets. Whitney two-isomorphism induces isometries of both integral graphic lattices. A formal example distinguishes their sensitivity to adding a bridge or a loop. Delaunay cells are transported by intrinsic lattice isometries. For graphic cycle lattices, their decomposition is recovered through integral coordinate hyperplanes. Intrinsic parity minima recover nonzero coordinate classes up to sign and their multiplicities. Integral cycle lattice isometry is equivalent to graphic matroid isomorphism after contracting coloops; integral cut lattice isometry is equivalent to graphic matroid isomorphism after deleting loops. Graphical reconstruction follows under the established 3-connectivity and reduction hypotheses.

The graphic matroid of an indexed network is constructed using the native Mathlib matroid interface. The development establishes correspondences for independence, bases, ranks, circuits, cocircuits, isomorphisms, duality and minors. It also treats matroid components, connected restrictions, graphic blocks and connectivity separations, with explicit finiteness hypotheses. A four-vertex path and a four-vertex star certify that isomorphic graphic matroids need not determine isomorphic graphs.

Elementary Whitney transformations preserve graphic matroids. Whitney two-isomorphism is formalized with an explicit edge correspondence, and its matroid invariance is established. For finite loopless networks with 3-connected simple support, nonseparating cocircuits characterize vertex stars, enabling reconstruction of vertex incidence from a graphic matroid isomorphism. An explicit Whitney twist produces nonisomorphic simple supports with isomorphic graphic matroids. The full Whitney two-isomorphism theorem is established for finite networks without isolated vertices, with a prescribed edge equivalence and independent vertex and edge universes. Its proof uses graphic block decomposition, generalized block cycles, virtual edge augmentation, recomposition and strong induction on the number of edges. When the source is loopless and its simple support is 3-connected, graphic matroid equivalence is equivalent to unoriented graphical isomorphism with any finite target without isolated vertices.

Earlier developments establish intrinsic dual lattices and discriminant groups, their nondegenerate symmetric bilinear pairings, and canonical identifications with critical groups under the appropriate connectivity hypotheses. The cycle and cut discriminant pairings are opposite under their common quotient identification, while incidence duality exchanges the corresponding discriminant structures isometrically. These results extend the earlier metric and structural study of integral graphic lattices.

See the [scientific synthesis](THEOREMES.md) for the scope of these results and the remaining questions.

The intrinsic graph Jacobian is defined through degree-zero divisors modulo principal divisors. For connected finite graphs, its monodromy pairing is symmetric, bilinear and perfect, with reduced and generalized Laplacian inverse formulas. It agrees with the cut lattice discriminant pairing and the negative of the cycle lattice pairing. Polar classes connect monodromy with electrical transfer coefficients and current reduction. The triangle provides an exact formal example.

## Library structure

| Directory | Scope |
|---|---|
| `Fondations` | Mathematical foundations |
| `Graphes` | Graph theory and matroid structures |
| `Matroides` | General matroid theory and graphic matroid correspondences |
| `Reseaux` | Electrical networks and arithmetic invariants |
| `Pavages` | Geometry and mathematics of square tilings |
| `Interfaces` | Connections between mathematical structures |
| `Constructions` | General constructions and parametric families |
| `Exemples` | Formally certified examples |
| `Certification` | Certification mechanisms |

## Formal verification

The latest consolidated scientific verification, dated December 26, 2026, covers 458 Lean modules, 4,830 selected declarations and 8,825 distinct inspected constants. All 8,585 constants from the preceding certified reference are preserved, with 240 additional constants. No anomalies, discrepancies or nonstandard axioms were reported. Formal verification is distinguished from conceptual and mathematical validation.

The [current reference](REPRISE.md) identifies the corresponding report and scientific revision.

## Building the project

The project uses Lean 4.37.1 and Mathlib v4.37.1.

```bash
lake exe cache get
lake build
```

## Documentation

Scientific and methodological documentation is primarily written in French.

- [Scientific synthesis](THEOREMES.md)
- [Conceptual conventions](DEFINITIONS.md)
- [Bibliography](BIBLIOGRAPHIE.md)
- [Methodology](METHODOLOGIE.md)
- [Current reference](REPRISE.md)
- [Detailed documentation](Documentation/)

## License

Apache License 2.0.
