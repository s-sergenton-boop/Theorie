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

Reference: milestone 183 (validated scientific state 182c), December 2026.

- 311 Lean modules;
- 5,031 distinct inspected constants (5,056 occurrences);
- 3,161 declarations in the historical audit selection.

The reference build and consolidated audit reported no warnings, anomalies or discrepancies, and only the usual Lean axioms. See the [consolidated audit](Documentation/Audit/LISTING.md) and [scientific milestone 183](Documentation/BILANS/BILAN-183.md).

Milestone 183 completes orientation IX.I: transfer coefficients, bilinear forms and Maxwell reciprocity, rank-one electrical transformations, integral current reduction and marked critical-group invariants, and arithmetic criteria for perfection with the necessary structural hypotheses. The treatment of the 1940 results of Brooks–Smith–Stone–Tutte records the qualification of Corollary 6.21 and a certified elementary counterexample to its unrestricted reading.

Weighted networks (orientation IX.J) have not been started. The long-term classification objective is a mathematical goal and is not being reinterpreted as a numerical enumeration target.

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
