# Étude 203 — X.A : théorie topologique et combinatoire des cartes

## Statut et référence

Étude scientifique préparatoire approuvée par l'utilisateur (« J'approuve cette étude. ») le 27 décembre 2026. Programme X approuvé au lot documentaire 202. Référence scientifique inchangée : lot 201, commit public 30d6ce9756e69036e979272f9bf0f542e25b8ee1 ; 484 modules, 4830 déclarations de la sélection historique, 9782 constantes distinctes. Lean 4.37.1, Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.

Les 40 objectifs A1–D10 sont des résultats attendus, non des acquis validés : aucune formalisation ni mission engagée. Les choix substantiels restent soumis à approbation ; point de réexamen obligatoire avant formalisation de X.A.4. L'enregistrement ne modifie pas la méthodologie et n'autorise pas de publication.

## 1. Références, lectures effectives et appréciation

### 1.1. Tutte — référence centrale

W. T. Tutte, *Combinatorial Oriented Maps*, Canadian Journal of Mathematics 31(5), 1979, 986–1004, [DOI 10.4153/CJM-1979-091-3](https://doi.org/10.4153/CJM-1979-091-3).

Titre exact corrigé par rapport au programme exploratoire X. Original consulté, passages des §§4–9 : composantes, sous-cartes, angles, scissions, caractéristique d'Euler et séparation. Repères :

- 4.2–4.3 : dualité des composantes, additivité de la caractéristique d'Euler ;
- 4.6 : détermination des sous-cartes par leurs sommets extérieurs ;
- 6.1–6.2 : scission de sommet, variation des faces et des composantes ;
- 6.3–6.4 : parité et majoration de la caractéristique d'Euler ;
- 6.5 : comportement de la caractéristique d'Euler des sous-cartes connexes ;
- 7.1–7.4 : stabilité des cartes planaires ;
- 8.1–8.7 : coupures, ceintures admissibles et séparation combinatoire ;
- 9.1 : dualité des coupures et contractions associées aux ceintures circulaires.

L'intérêt principal est la démonstration combinatoire indépendante de la réalisation topologique. Stratégie : scissions de sommets, contrôle des cycles de permutations et des composantes, induction sur les scissions, puis sur l'ordre des ceintures. Ne pas identifier la séparation combinatoire au théorème topologique général de Jordan.

### 1.2. Gross–Tucker

J. L. Gross et T. W. Tucker, *Topological Graph Theory*, Wiley, 1987. Lecture ciblée des §§3.2.3–3.2.6 (systèmes de rotations, systèmes purs et surfaces orientables, représentations et parcours faciaux), et passages du §3.3 relatifs à la classification des surfaces et à Euler. Théorème 3.2.3, principe attribué conjointement à Heffter et Edmonds par les auteurs. Exemplaire numérisé consulté sur StudyLib (notice et texte accessibles lors de l’étude). La réalisation cellulaire et son unicité à équivalence orientée près requièrent un travail topologique distinct.

### 1.3. Mohar–Thomassen

B. Mohar et C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001. [Extrait du chapitre 3](https://www.cs.columbia.edu/~tim/teaching/cs4203/Rotations.pdf), th. 3.2.4, preuve et cor. 3.2.5, pp. 90–91. Détermination d'un plongement cellulaire orientable de multigraphe connexe non vide en arêtes par son système de rotations, à équivalence appropriée près ; pour les équivalences non nécessairement orientées, distinguer la réversion simultanée des rotations. La démonstration utilise notamment l'extension d'homéomorphismes. Ne pas présumer ces résultats dans Mathlib.

### 1.4. Lazarus

F. Lazarus, *Topology of Combinatorial Surfaces*, notes du 4 novembre 2020, [texte](https://pagesperso.g-scop.grenoble-inp.fr/~lazarusf/Enseignement/surfaceTopology.pdf). Lectures des §§2.1.2–2.1.4, lemmes 2.6, 2.8 et 2.9, définition 2.15, passages de §2.2/théorème 2.20. Contraction non boucle, suppression sous conditions, dualité des opérations, subdivisions, équivalence combinatoire et réduction en formes normales de surfaces. Attention aux conditions excluant la disparition de sommets ou faces, aux cartes à une seule arête et à la distinction entre équivalence combinatoire et homéomorphisme effectivement construit.

### 1.5. Dufourd

J.-F. Dufourd, *Discrete Jordan Curve Theorem: A Proof Formalized in Coq with Hypermaps*, STACS 2008, 253–264, [DOI 10.4230/LIPIcs.STACS.2008.1349](https://doi.org/10.4230/LIPIcs.STACS.2008.1349). Résumé, présentation des hypercartes, définition 2.3, théorème 2.4 et corollaire 2.5 consultés. Démonstration formelle complète non expertisée. Indice de faisabilité du théorème du genre et d'une séparation discrète, non une autorisation de transposer l'architecture Coq. Les hypercartes ont une formule d'Euler propre qui se spécialise dans le cas des cartes.

### 1.6. Référence complémentaire et bilan

J. Erickson, *Planar Tree-Cotree* (2023), [notes](https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/10-planar-tree-cotree.html), passages sur suppression-contraction, dualité cycle-coupure, arbres et coarbres et Euler. Présentation moderne complémentaire. Tutte et Lazarus : priorité très élevée pour la partie combinatoire ; Gross–Tucker : très élevée pour la réalisation ; Mohar–Thomassen : élevée ; Dufourd et Erickson : complémentaires. Aucune lecture intégrale des ouvrages ni nouvelle preuve revendiquée. Les références secondaires ne remplacent pas les originaux.

## 2. Acquis validés au lot 201, distincts des objectifs

Acquisition ciblée par GitHub en lecture seule, au commit indiqué : Documentation/Audit/index.tsv, Graphes/MapDarts.lean, Graphes/RotationMaps.lean, Graphes/MapConnectivity.lean, Graphes/MapIncidence.lean, Graphes/MapDuality.lean, Graphes/PlaneDrawings.lean, Graphes/GraphicContraction.lean, Graphes/GraphicDeletion.lean, Graphes/TreeDuality.lean, Graphes/GraphicRankDuality.lean, Matroides/GraphicMatroidTransport.lean et Graphes/SignedCircuitsCocircuits.lean. GraphicTreeBases est repéré par l'index. Le chemin tenté Matroides/GraphicMatroidDuality.lean n'a pas été obtenu ; pas de déduction sur son contenu.

- MapDarts : Dart E = E × Bool, involution de renversement sans point fixe, orbites Classes, étiquetage.
- RotationMaps : RotationMap E repose sur une permutation ρ, renversement θ et permutation faciale φ = ρ ∘ θ (convention Lean : Dart.reverse.trans M.rotation), sommets et faces comme classes, dualité involutive, réseaux primal et dual, Realizes.
- MapConnectivity : connexité par brins, parcours, équivalence de connexité primal-dual.
- MapIncidence : orthogonalité des incidences, caractéristique χ = V − E + F, invariance duale.
- MapDuality : canonical_dual_iff et realizes_dual_iff établissent la dualité d'incidence exactement sous connexité et χ = 2 dans leurs contextes. Ils excluent explicitement toute conclusion de réalisation géométrique ou topologique.
- GraphicContraction, GraphicDeletion, TreeDuality, GraphicRankDuality, GraphicTreeBases, SignedCircuitsCocircuits, GraphicMatroidTransport : opérations sur les réseaux, arbres couvrants complémentaires, rangs et circuits/cocircuits. Réemploi à privilégier ; la compatibilité avec opérations de cartes reste à établir.
- PlaneDrawings : arcs continus injectifs, conditions d'incidence et de non-intersection. PlaneDrawing.no_loop atteste que les boucles sont exclues par cette représentation. Les cartes peuvent avoir boucles, arêtes parallèles, ponts et parcours faciaux répétés.

Conserver intégralement RotationMap et les conventions historiques. Ne pas reconstruire les objets existants ni modifier PlaneDrawing pour absorber la topologie générale ; proposer une interface distincte si nécessaire.

## 3. Mathlib verrouillée

Sources consultées à 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf :

- Mathlib/GroupTheory/Perm/Cycle/Basic.lean : SameCycle, SameCycle.setoid, sameCycle_conj, sameCycle_inv, IsCycle, puissances, permutations sur sous-types ;
- Mathlib/GroupTheory/Perm/Cycle/Type.lean : cycleType, cycleType_inv, cycleType_conj, sign_of_cycleType, sum_cycleType, décomposition cyclique ;
- Mathlib/GroupTheory/Perm/Sign.lean : sign, sign_mul, sign_trans, transpositions et signe ;
- Mathlib/Logic/Equiv/Set.lean : équivalences de sous-types ;
- Mathlib/Combinatorics/SimpleGraph/Connectivity/Connected.lean : connexité et transports, à utiliser sans perdre le caractère indexé des arêtes ;
- Mathlib/Topology/Constructions.lean et Constructions/SumProd.lean : topologies quotient et constructions ;
- Mathlib/Topology/Connected/Basic.lean et PathConnected.lean : connexité, connexité par arcs, composantes ;
- Mathlib/Topology/Compactness/Compact.lean et Separation/Hausdorff.lean : compacité, Hausdorff ;
- Mathlib/Geometry/Manifold/ChartedSpace.lean et Instances/Sphere.lean : cartes, OpenPartialHomeomorph, projection stéréographique ;
- Mathlib/Analysis/Convex/Topology.lean : ressources auxiliaires.

CycleType omet les points fixes alors que les orbites de longueur un comptent comme sommets/faces : les intégrer dans le comptage. Quelques anciens chemins topologiques tentés étaient inaccessibles (Topology/Instances/Sphere, Topology/Manifold/Basic) ; les chemins effectifs Geometry/Manifold ci-dessus ont été consultés. Aucun théorème général de réalisation de cartes ou de classification de surfaces n'a été identifié dans les fichiers consultés ; ceci ne prouve pas une absence dans toute Mathlib. Vérification complémentaire indispensable avant X.A.4, notamment signatures à la révision locale. Pas de compilation ni de consultation directe de WSL.

## 4. Conventions, hypothèses et difficultés

Précarte finie éventuellement non connexe ; carte connexe au sens de DartConnected, avec brins non vides. Ne pas imposer la connexité dans RotationMap. Pour c composantes, χ = |V| − |E| + |F| et genre total g = c − χ/2 ; d'abord établir parité et non-négativité, puis seulement relier au genre topologique. En particulier, χ = 2 − 2g en cas connexe. Planéité combinatoire : genre nul, et dans le cas connexe χ = 2.

La représentation par brins omet les sommets isolés ; la contraction de l'unique arête entre deux sommets, par exemple, ne peut représenter le sommet isolé par des brins. Préciser les domaines des opérations et les cas élémentaires à une arête, ne pas introduire prématurément une nouvelle structure pour ces cas. Conserver les boucles et parallèles ; distinguer la frontière d'une face (parcours pouvant se répéter) du bord d'un disque injectivement plongé. Une face cellulaire est un disque ouvert, pas nécessairement d'adhérence à frontière simple.

## 5. Programme approuvé : 40 objectifs attendus

### X.A.1 — Fondements combinatoires des cartes (10 objectifs)

| Réf. | Objectif |
|---|---|
| A1 | Théorie des transports et isomorphismes de cartes préservant rotations et renversements |
| A2 | Transports des orbites de sommets et de faces, des réseaux associés et de la dualité |
| A3 | Définition des composantes d'une précarte à partir des déplacements entre brins |
| A4 | Décomposition canonique en cartes connexes et invariance des composantes sous dualité |
| A5 | Caractéristique d'Euler des composantes et formule d'additivité |
| A6 | Degrés des sommets, degrés des faces et formules de double comptage |
| A7 | Angles d'une carte, incidences sommet-face et correspondance des angles duaux |
| A8 | Segments et secteurs d'orbites cycliques, partitions et complémentarité |
| A9 | Théorie des permutations induites par restriction à une partie d'un ensemble fini, suivant l'ordre cyclique |
| A10 | Comptage des orbites après composition avec une transposition : fusion et scission |

A1–A6 prolongent le patrimoine, A7–A10 fournissent les constructions nécessaires à la suite. A10 : pour une permutation p et une transposition τ de deux éléments distincts, le nombre de cycles (points fixes inclus) de pτ est c(p)+1 si les éléments sont dans le même cycle ; c(p)−1 sinon. Mécanisme de scission/fusion des cycles de sommets ou de faces. Les conventions de composition devront être explicites.

### X.A.2 — Opérations sur les cartes et théorème du genre (10 objectifs)

| Réf. | Objectif |
|---|---|
| B1 | Construction des sous-précartes par restriction à des familles d'arêtes et caractérisation de leurs sommets |
| B2 | Scission d'un sommet entre deux angles et opération inverse de fusion |
| B3 | Comportement des faces et des composantes lors d'une scission — Tutte 6.1–6.2 |
| B4 | Théorème du genre : parité de χ, inégalité χ ≤ 2c et positivité du genre |
| B5 | Théorie de la planéité combinatoire et de sa stabilité par dualité et restriction — Tutte 7.1–7.4 |
| B6 | Suppression d'une arête dans une carte et détermination de la variation des sommets, faces et composantes |
| B7 | Contraction d'une arête non boucle, préservation de la connexité et comportement de la caractéristique d'Euler |
| B8 | Dualité suppression-contraction et compatibilité avec les opérations graphiques historiques |
| B9 | Subdivisions d'arêtes et de faces, invariance du genre et de la caractéristique d'Euler |
| B10 | Arbres et coarbres, décomposition arborescente duale et complément résiduel de cardinal 2g |

Stratégie de B4 : scinder successivement les sommets jusqu'aux cartes élémentaires, contrôler χ et c à chaque opération. B5 : pour une restriction éventuellement non connexe, la stabilité s'entend composante par composante. B6–B8 : distinguer arêtes régulières/singulières selon les faces incidentes, ponts et boucles. Quand l'arête supprimée est incidente à deux faces distinctes et qu'aucun sommet ne disparaît, V'=V, E'=E−1, F'=F−1, χ'=χ. Si les deux incidences concernent la même face, une scission de face et une modification de connexité sont possibles, sous les conditions appropriées. Ne pas imposer une totalisation qui masquerait ces hypothèses. B10 : pour carte connexe, partition E = T ⊔ C ⊔ L avec T arbre couvrant primal, C correspondant à un arbre couvrant dual, |L| = 2g. Le cas g=0 doit retrouver les acquis de TreeDuality au lieu de les dupliquer.

### X.A.3 — Théorie combinatoire de la séparation et théorème de Jordan (10 objectifs)

| Réf. | Objectif |
|---|---|
| C1 | Sommets intérieurs, extérieurs et d'attachement des sous-cartes |
| C2 | Sous-précartes complémentaires et unicité déterminée par les sommets extérieurs — Tutte 4.6 |
| C3 | Monotonie de la caractéristique d'Euler pour les sous-cartes connexes — Tutte 6.5 |
| C4 | Définition des coupures combinatoires par secteurs et propriété de planéité — Tutte 8.1–8.2 |
| C5 | Définition des ceintures, ceintures circulaires et ceintures admissibles |
| C6 | Secteurs et segments gauche-droite, cycles de frontière et leurs relations duales |
| C7 | Réduction d'une ceinture admissible par scission de sommet — Tutte 8.3 |
| C8 | Théorème combinatoire de Jordan : existence et unicité de la coupure gauche — Tutte 8.4–8.5 |
| C9 | Existence de la sous-carte complémentaire droite et propriétés des frontières — Tutte 8.6 |
| C10 | Contractions associées aux ceintures, dualité et conséquences pour les séparations — Tutte 8.7 et 9.1 |

Hypothèses essentielles : carte planaire dans les théorèmes de séparation, ceinture admissible (secteurs gauches disjoints) ; distinguer ceinture circulaire, avec sommets distincts, et ceinture admissible générale. Un cutting de Tutte n'est pas nécessairement la sous-carte induite par une restriction de brins, car plusieurs sommets extérieurs peuvent se situer au même sommet de la carte. Stratégie : résultats locaux de scission, ordre un, réduction d'une ceinture d'ordre supérieur en préservant les données pertinentes, induction, reconstruction et unicité. Ne pas ramener C8 à la seule dualité circuit-cocircuit. Intérêt T17 : séparation de configurations et contrôle de frontières complémentaires, sans inférer de réalisabilité géométrique.

### X.A.4 — Réalisations topologiques des cartes (10 objectifs)

| Réf. | Objectif |
|---|---|
| D1 | Réalisation topologique du graphe indexé sous forme de complexe unidimensionnel, autorisant les boucles |
| D2 | Construction des cellules faciales à partir des orbites et de leurs parcours d'incidence |
| D3 | Construction de l'espace topologique associé à la carte par recollement des cellules |
| D4 | Compacité, séparation de Hausdorff et correspondance des composantes connexes |
| D5 | Caractérisation des voisinages locaux et structure de surface sans bord |
| D6 | Orientabilité et réalisation cellulaire compatible avec les rotations prescrites |
| D7 | Invariance du type topologique par subdivision, contraction non boucle et suppression régulière |
| D8 | Classification combinatoire de genre zéro par réduction aux cartes sphériques élémentaires |
| D9 | Réalisation sur la sphère des cartes connexes de caractéristique d'Euler deux |
| D10 | Compatibilité des réalisations sphériques avec les plongements plans, les graphes historiques et les conditions du principe de rotation |

Construction envisagée : points par sommet, intervalles par arête et disques par face, recollement via permutations et parcours d'incidence, avec prise en compte des répétitions et des faces de petit degré. Prouver les propriétés locales et globales du quotient, ne pas les supposer ; traiter le domaine des opérations qui préservent réellement la surface. Approche ciblée sur le genre zéro par transformations élémentaires, plutôt que classification de toutes les surfaces compactes. Pour une carte finie connexe de χ=2, obtenir un homéomorphisme de la surface réalisée vers la sphère ; choisir un point intérieur à une face pour la projection stéréographique. PlaneDrawing historique n'est applicable que dans son périmètre sans boucle. La réciproque topologique générale et l'unicité complète du plongement cellulaire au sens de Heffter–Edmonds restent à examiner ; ne pas assimiler réalisation construite et résultat général.

**Point de réexamen scientifique obligatoire avant formalisation de X.A.4** : prérequis Mathlib, définitions de réalisation et d'équivalence, hypothèses des théorèmes, stratégie de preuve et approbation des choix substantiels. Ce réexamen ne doit pas servir à abandonner silencieusement l'étape.

## 6. Dépendances et appréciation

X.A.1 → X.A.2 → X.A.3 et X.A.4. Les deux dernières partagent les mêmes fondements mais sont essentiellement indépendantes : préserver la séparation combinatoire de toute dépendance topologique injustifiée. Complexité estimée : X.A.1 modérée (prérequis élevés), X.A.2 élevée (prérequis élevés), X.A.3 très élevée (prérequis moyens), X.A.4 très élevée (prérequis à approfondir). Quarante objectifs ne constituent pas une estimation du nombre de déclarations Lean.

Apports à X.B (planéité), X.C (plongements convexes), X.D (orientations bipolaires), X.E (rectangulations), X.F (extensions partielles), X.G (longueur extrémale) et X.J–K (réseaux électriques plans). T15 : rapprochement cartes-réseaux-réalisations. T16 : invariants et structure, non énumération algorithmique. T17 : séparation, frontières, parties complémentaires, sans confondre réalisation combinatoire et complétion parfaite simple avec prescriptions dimensionnelles. La théorie a sa pertinence indépendante pour la mission initiale.

Arbitrages approuvés : référence centrale Tutte ; préservation de RotationMap ; priorité à la combinatoire ; cas dégénérés explicites ; réexamen de X.A.4 ; maintien de la méthodologie de production, expertise, intégration et certification. Aucune décomposition en missions ni formalisation engagée, aucune nouvelle validation formelle, aucune publication autorisée.
