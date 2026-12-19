# Théorie

A Lean 4 formalization of the mathematics of squared rectangles, electrical networks, graph theory and related algebraic structures.

## Scientific objectives

Théorie aims to develop a rigorous and interconnected mathematical framework for the study of squared rectangles and squares, combining geometry, electrical network theory, graph theory, algebra, arithmetic and matroid theory.

The project pursues two long-term scientific objectives:

- A general structural correspondence between square tilings and marked electrical maps;
- An effective and formally certified classification of perfect simple primitive square tilings.

These objectives guide the development of the library and are not claimed to have been achieved in their full generality.

## Library structure

| Directory | Scope |
|---|---|
| `Fondations` | Mathematical foundations |
| `Graphes` | Graph theory and matroid structures |
| `Reseaux` | Electrical networks and arithmetic invariants |
| `Pavages` | Geometry and mathematics of square tilings |
| `Interfaces` | Connections between mathematical structures |
| `Constructions` | General constructions and parametric families |
| `Exemples` | Formally certified examples |
| `Certification` | Certification mechanisms |

## Formal reference state

Reference: milestone 189 (validated IX.J.3 scientific state), December 2026.

- 382 Lean modules;
- 5,964 distinct inspected constants (5,994 occurrences);
- 3,866 declarations in the historical audit selection.

The reference build and consolidated audit reported no warnings, anomalies or discrepancies, and only the usual Lean axioms. See the [consolidated audit](Documentation/Audit/LISTING.md) and [scientific milestone 189](Documentation/BILANS/BILAN-189.md).

Milestone 183 completes orientation IX.I: transfer coefficients, bilinear forms and Maxwell reciprocity, rank-one electrical transformations, integral current reduction and marked critical-group invariants, and arithmetic criteria for perfection with the necessary structural hypotheses. The treatment of the 1940 results of Brooks–Smith–Stone–Tutte records the qualification of Corollary 6.21 and a certified elementary counterexample to its unrestricted reading.

Milestone 185 completes IX.J.1 on weighted electrical networks: weighted Laplacians, Dirichlet and Thomson principles, effective resistance, Rayleigh monotonicity, transfer forms and coefficients, rational-to-real compatibility and exact regression certificates. All 58 approved objectives of IX.J.1 are validated, with 17 new modules, 17 definitions and 199 theorems. The long-term classification objective is a mathematical goal and is not being reinterpreted as a numerical enumeration target.

Milestone 187 completes IX.J.2: weighted matrix-tree and matrix-forest results, multivariate tree and forest polynomials, graphic basis polynomials, variable root counts, weighted electrical ratios and exact certificates. All 45 approved objectives are covered, with 27 new modules, 12 definitions and 154 theorems.

Milestone 189 completes IX.J.3: the weighted all-minors matrix-tree theorem of Chaiken for undirected networks over arbitrary commutative rings, doubly rooted spanning forests, signed incidence minors, forest cofactor and inverse identities, transfer forms, separation identities and exact certificates. All 34 approved objectives are covered, with 27 new modules, 34 definitions and 289 theorems. The general theorem requires neither positivity, connectivity nor invertibility. Totalized inverse identities are distinguished from invertibility criteria, and physical interpretations retain their necessary hypotheses. At milestone 189, IX.J.4 and subsequent stages had not yet been started.

## Building the project

The project uses Lean 4.33.1 and Mathlib v4.33.1.

```bash
lake exe cache get
lake build
```

## Documentation

The scientific and methodological documentation is currently written primarily in French.

- [Project navigation](LISTING.md)
- [Scientific overview](THEOREMES.md)
- [Definitions](DEFINITIONS.md)
- [Bibliography](BIBLIOGRAPHIE.md)
- [Methodology](METHODOLOGIE.md)
- [Current scientific state](REPRISE.md)
- [Detailed documentation](Documentation/LISTING.md)
- [Scientific programme IX.I–IX.L](Documentation/PROGRAMME-IX-I-L.md)
- [Consolidated audit artifacts](Documentation/Audit/LISTING.md)

## License

Apache License 2.0.

## Milestone 190 — IX.J.4 integrated and certified

The Burton–Pemantle transfer-current theorem is integrated into the official scientific corpus: transfer matrices, projections, multivariate polynomial proof, specializations, mixed prescriptions, structural consequences and six exact scientific certificates.

Mission018 covers all 39 scientific objectives and accounts for all 182 experimental declarations: 172 declarations integrated into 19 new modules (12 definitions and 160 theorems), and ten declarations replaced through reuse of generic, historical or Mathlib results.

Consolidated certification of December 19, 2026: 401 modules, 4038 audited declarations and 6209 distinct constants; standard axioms only, no warnings requiring examination, no anomalies or divergences.

P1, P2 and P3 approved. P3 was approved on 19 December 2026. Milestone 190 is the current approved scientific reference; milestone 189 with E7 remains the latest published reference. Publication of milestone 190 was explicitly authorized on 19 December 2026; remote concordance is to be verified after publication. IX.K and IX.L remain unstarted.

See the [milestone 190 report](Documentation/BILANS/BILAN-190.md), the [integration study](Documentation/ETUDES/ETUDE-190-INTEGRATION.md) and the [scientific programme](Documentation/PROGRAMME-IX-I-L.md).
