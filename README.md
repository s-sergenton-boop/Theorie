# Théorie

A formally verified mathematical library for the study of rectangles and squares tiled by squares, particularly tilings with pairwise distinct side lengths. Developed in Lean and Mathlib, it connects geometry, electrical networks, graph theory, arithmetic and matroid theory.

## Major mathematical results

- **Square tilings.** Rational commensurability, primitive normalization, finiteness at fixed order, minimum nontrivial perfect order nine, and certified simple perfect primitive tilings of a 32 × 33 rectangle and a 112 × 112 square. Existence for prescribed positive rational aspect ratios.
- **Electrical networks.** Kirchhoff laws, Dirichlet and Thomson principles, effective resistance, reciprocity and Rayleigh monotonicity.
- **Matrix-tree and transfer-current theorems.** General weighted all-minors matrix-tree theorem over arbitrary commutative rings, without positivity or connectivity assumptions. Burton–Pemantle determinant identities, including mixed inclusion and exclusion prescriptions.
- **Whitney two-isomorphism theorem.** For finite networks without isolated vertices, graphic matroid isomorphism is equivalent to Whitney two-isomorphism with prescribed edge correspondence. Graphical reconstruction is established under appropriate 3-connectivity hypotheses.
- **Integral cycle and cut lattices.** Voronoi relevant vectors correspond exactly to signed circuits and signed bonds. Integral lattice isometries characterize graphic matroid isomorphism after contracting coloops for cycle lattices, or deleting loops for cut lattices. Delaunay geometry and intrinsic parity minima provide coordinate reconstruction.
- **Graph Jacobians and discriminants.** Perfect monodromy pairing for connected finite graphs, with Laplacian inverse formulas and canonical compatibility with the opposite discriminant pairings of cycle and cut lattices.

## Metric Albanese tori and graph Torelli theorems

- Construction of compact metric Albanese tori as quotients of real cycle spaces by integral cycle lattices, including arbitrary strictly positive edge lengths.
- Origin-preserving isometries of these tori correspond to integral lattice isometries through real linear isometric lifts and quotient descent.
- C1 reduction contracts bridges and all but one representative of each C1 class. Deleting at most two edges of the reduced graph preserves reachability within each component. The reduced matroid on C1 classes is independent of the representatives.
- Weighted reduction preserves the metric Albanese torus when each reduced edge receives the sum of the lengths in its C1 class. The graph, edge correspondence, integral cycle equivalence and metric transport share a common explicit construction.
- The unit triangle has Voronoi cell [−g/2, g/2], where the integral cycle generator g has norm √3. Its metric Albanese torus is isometric to ℝ/(√3 ℤ).
- Combinatorial Torelli: unit-length Albanese tori are isometric exactly when the graphs obtained by contracting bridges have isomorphic graphic matroids.
- Strictly positive edge weights preserve the graphic Delaunay decomposition under the canonical linear transport, not necessarily its metric.
- Metric Torelli: weighted Albanese tori are isometric exactly when their C1 reductions have isomorphic graphic matroids with matching aggregated edge lengths.
- Strong reconstruction holds under the appropriate edge-connectivity and bilateral loopless vertex 3-connectivity hypotheses.
- A weighted triangle and a weighted quadrilateral of total length six have isometric Albanese tori despite being nonisomorphic graphs. Both have quadratic form 6k².

## Combinatorial maps

The library establishes permutation transport, cyclic orders, connected components, vertex and edge operations, restrictions and combinatorial genus monotonicity. It includes submaps, cuttings, admissible and circular belts, combinatorial Jordan separation, belt contractions and duality results under their precise hypotheses. General topological realization of combinatorial maps remains outside the established scope.

## Open objectives and limitations

The general structural correspondence between square tilings and marked electrical maps, and the classification of perfect simple primitive square tilings, remain long-term objectives. A further long-term objective is the existence and construction of simple perfect primitive tilings under prescribed geometric and arithmetic constraints, including completion of partial tilings while preserving the prescribed squares. General realizability and completion criteria are not established. Minimality and uniqueness of the certified 112 × 112 square are not established.

C1 reduction establishes edge connectivity and matroid invariance, not vertex connectivity or unrestricted uniqueness up to graph isomorphism. The Torelli results concern finite graphs with strictly positive edge lengths; general tropical curves are outside their scope.

## Formal verification

The consolidated verification of December 29, 2026 covers 511 Lean modules and 12,025 distinct inspected constants. All 9,782 historical constants are preserved, with 2,243 additions and no detected changes to historical signatures, types, bodies or axioms. The historical axiom selection contains 4,830 declarations, supplemented by individual audits covering all 1,541 integration correspondences. No warnings requiring examination, anomalies, discrepancies or nonstandard axioms were reported.

## Building

Lean 4.37.1 and Mathlib v4.37.1.

```bash
lake exe cache get
lake build
```

## Documentation

Exact statements, hypotheses and proofs are given in the Lean sources. Further documentation is primarily in French:

- [Scientific synthesis](THEOREMES.md)
- [Conceptual conventions](DEFINITIONS.md)
- [Bibliography](BIBLIOGRAPHIE.md)
- [Methodology](METHODOLOGIE.md)
- [Current reference](REPRISE.md)
- [Detailed documentation](Documentation/)

## License

Apache License 2.0.
