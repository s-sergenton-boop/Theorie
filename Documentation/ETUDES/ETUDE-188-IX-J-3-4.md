# Étude 188 — IX.J.3 et IX.J.4 : mineurs signés et courants de transfert

19 décembre 2026. Programme scientifique conjoint de 73 objectifs approuvé
explicitement par l'utilisateur après présentation dans la conversation
principale. Lot exclusivement documentaire ; aucune production, mission,
formalisation, compilation ni publication engagée. Référence scientifique locale
et publique : [bilan 187](../BILANS/BILAN-187.md),
[commit 100f262b32ea715d87c05996f9a03ae610bcb1e2](https://github.com/s-sergenton-boop/Theorie/commit/100f262b32ea715d87c05996f9a03ae610bcb1e2).

## 1. Référence, pertinence et périmètre

355 modules, 3543 déclarations auditées, 5555 constantes distinctes,
5582 occurrences, 3217 tâches Lake ; aucun avertissement à examiner,
aucune anomalie ni divergence rapportés. IX.J.2 : 45/45 objectifs,
166 déclarations explicites nouvelles (12 définitions, 154 théorèmes),
27 modules, P3 acquise. Lean 4.33.1 ; Mathlib verrouillée
0df444a360eaa60ab8c11dca51a86af692955474.

Les deux étapes constituent l'aboutissement d'IX.J : relations entre
déterminants, structure combinatoire et propriétés électriques. Elles
restent distinctes, avec fondations communes et dépendances limitées.
Le programme est fondé sur la littérature et sur les acquis 187 ;
les résultats A–L ci-dessous sont **attendus, non formalisés ni certifiés**.
Le théorème de tous les mineurs sera traité dans le cadre des réseaux
non dirigés pondérés à arêtes indexées (multigraphes, parallèles, boucles,
réseaux non connexes). La généralité dirigée non symétrique de Chaiken
n'est pas revendiquée. Le théorème de Burton–Pemantle est traité dans
son cadre fini, pondéré, sans théorie probabiliste autonome.
T15 et T16 restent des objectifs scientifiques de long terme, sans
réinterprétation algorithmique de T16.

## 2. Littérature effectivement consultée

### 2.1 Seth Chaiken (B12)

S. Chaiken, A Combinatorial Proof of the All Minors Matrix Tree Theorem,
SIAM Journal on Algebraic and Discrete Methods 3(3), 1982, 319–329.
[DOI 10.1137/0603033](https://doi.org/10.1137/0603033).
Résumé original SIAM et passages du texte numérisé (notamment
description des forêts, orientation des arcs, annulation des termes
et parité des correspondances entre ensembles de racines ; mention
de la section 2). Pas de revendication de lecture intégrale de la preuve.
La version générale est dirigée : sommes de colonnes nulles, arcs
orientés à partir de la racine de l'un des deux ensembles. La version
symétrique suffit au cadre historique de Théorie ; il ne s'agit pas de
prétendre formaliser l'intégralité du résultat dirigé.

### 2.2 David G. Wagner

D. G. Wagner, Combinatorics of Electrical Networks, University of
Waterloo, [notes](https://www.math.uwaterloo.ca/~dgwagner/Networks.pdf),
section I, théorème 7 (p. 10), conventions de signes, formule pondérée,
et passages des preuves Cauchy–Binet et Kirchhoff pondéré.
La formule de tous les mineurs non dirigés fait intervenir les deux
signes de suppression d'indices et le signe de la permutation associée
à la forêt reliant les racines. La preuve s'inscrit dans le prolongement
de Cauchy–Binet ; les notes ne détaillent pas intégralement le traitement
des signes. La voie par colonnes unitaires proposée en §5 est une
adaptation algébrique aux acquis de Théorie, non une transcription de
la preuve originale de Chaiken.

### 2.3 Burton et Pemantle

R. Burton et R. Pemantle, Local Characteristics, Entropy and Limit
Theorems for Spanning Trees and Domino Tilings via Transfer-Impedances,
The Annals of Probability 21(3), 1993, 1329–1371.
[Publication numérisée](https://math.bme.hu/~balint/oktatas/perkolacio/percolation_papers/burton_pemantle.pdf).
Introduction, théorème 4.2 (p. 1341), passages de sa preuve et corollaire
4.4 (événements mixtes inclusion/exclusion) consultés. Théorème
déterminantal des présences simultanées d'arêtes ; le cadre original
comprend les graphes périodiques et forêts couvrantes essentielles.
Ne retenir ici que le cadre fini et ne pas importer leur normalisation
de Green sans contrôle des conventions électriques. Pas de lecture
exhaustive des résultats asymptotiques.

### 2.4 Lyons et Peres

R. Lyons et Y. Peres, Probability on Trees and Networks, Cambridge
University Press, 2016, [texte en ligne](https://rdlyons.pages.iu.edu/prbtree/prbtree.html),
chap. 4, §4.2, passages consacrés au théorème des courants de transfert,
projection et contraction, (4.3)–(4.8), commentaires historiques et
mesures déterminantales. La présentation pondérée complète Burton–
Pemantle. Les auteurs attribuent le cas à deux arêtes à Brooks, Smith,
Stone et Tutte (1940), en lien direct avec les pavages. Cette attribution
est celle de Lyons–Peres ; pas de nouvelle vérification intégrale du
texte original B02 dans cette étude. La preuve par contraction n'est
pas retenue comme voie prioritaire : les polynômes du lot 187 permettent
une voie algébrique.

### 2.5 Russell Lyons

R. Lyons, Determinantal Probability Measures, Publications Mathématiques
de l'IHÉS 98, 2003, 167–212,
[DOI 10.1007/s10240-003-0016-0](https://doi.org/10.1007/s10240-003-0016-0),
[texte](https://rdlyons.pages.iu.edu/pdf/bases.pdf).
Introduction et passages de la section 2, (2.1)–(2.2), représentation
des matroïdes graphiques, projection orthogonale sur les étoiles et
mesure uniforme des arbres ; passage de la section 8 sur les projections.
Continuité entre IX.H et IX.J.4. La théorie générale des mesures
déterminantales et l'association négative générale restent différées.

### 2.6 De Jong et Shokrieh

R. de Jong et F. Shokrieh, Metric Graphs, Cross Ratios, and Rayleigh's
Laws, Rocky Mountain Journal of Mathematics 52(4), 2022, 1403–1422,
[DOI 10.1216/rmj.2022.52.1403](https://doi.org/10.1216/rmj.2022.52.1403),
[texte publié](https://par.nsf.gov/servlets/purl/10425770).
Sections 7C–7D, théorème 7.8, (7-1)–(7-2) et conséquences consultés :
projections de Kirchhoff sur cycles et complément orthogonal,
coefficients croisés, connexion au théorème de transfert. La matrice
diagonale de longueurs D correspond à C⁻¹ dans les conventions ci-dessous.
Lien direct avec IX.K. Pas de revendication de lecture intégrale.

## 3. Acquis validés — acquisition ciblée

Consultation en lecture seule du dépôt au commit 187 : REPRISE.md,
METHODOLOGIE.md, BIBLIOGRAPHIE.md, Documentation/BILANS/BILAN-187.md,
Documentation/ETUDES/ETUDE-187-INTEGRATION.md,
Documentation/PROGRAMME-IX-I-L.md, Documentation/Audit/rapport.json,
Graphes/LISTING.md, Reseaux/LISTING.md, Fondations/LISTING.md et
lake-manifest.json. Certains listings modulaires ne recensent pas
explicitement tous les ajouts 187 ; le registre exhaustif permet de
les identifier. Réserve documentaire à examiner ultérieurement ;
pas de révision générale des index modulaires lors de ce lot.

Sources Lean consultées directement (lecture ciblée, pas relecture
exhaustive de chaque preuve) :

- Fondations/CauchyBinet.lean : det_mul_eq_sum_indexSubsets, choix commun
  d'indices du sous-ensemble, formule rectangulaire sur anneau commutatif.
- Fondations/WeightedCauchyBinet.lean : det_mul_diagonal_mul_transpose_eq_sum_indexSubsets,
  det_mul_diagonal_mul_transpose_eq_sum_gramSubsets, facteurs diagonaux.
- Graphes/RootedForests.lean : IsRootedForest,
  isRootedForest_iff_reachesBoundary_card, préservation des parcours.
- Reseaux/WeightedMatrixTree.lean : reducedLaplacian_restrictEdges_det_eq_indicator_ring,
  weightedReducedLaplacian_det_eq_rootedForestSum,
  weightedReducedLaplacian_singleton_det_eq_spanningTreeSum.
- Reseaux/WeightedForestEnumeration.lean : sommes pondérées et indépendance
  de la racine des arbres.
- Reseaux/ForestPolynomialCoefficients.lean : coefficients 0/1,
  monômes de parties, degré et multiaffinité.
- Reseaux/WeightedTransferForms.lean : weightedGroundedTransferForm,
  weightedSourceTransfer, symétrie, énergie, indépendance du sol.
- Reseaux/WeightedTransferCoefficients.lean : weightedPotentialTransfer,
  weightedCurrentTransfer, réciprocité et indépendance du sol, boucles.
- Graphes/IncidenceSpaces.lean : cycleSpace, cutSpace, rang et dimensions.
- Graphes/IncidenceDuality.lean : cycleSpace_isCompl_cutSpace et orthogonalité.
- Fondations/RankOneUpdates.lean : mises à jour de rang un et Woodbury.

Acquis complémentaires repérés dans le registre et les index, sans
revendication de lecture directe de toutes leurs sources : IncidenceUnimodular,
GraphicForests, GraphicBasisExtension, BasisPolynomial, ForestPolynomials,
WeightedLaplacian, WeightedReducedLaplacian, WeightedForestPositivity,
WeightedForestBoundaryCases, WeightedTreeEdgeResistance.
En particulier, sum_weightedSpanningTrees_containing_eq_resistance,
rapport résistance/forêt et somme des arbres contenant une seule arête
sont déjà acquis (lot 187) : les utiliser comme contrôles, non comme
nouveaux résultats. Réutiliser également le développement diagonal des
déterminants (bloc F de l'étude 186, certifié au 187), sans le reproduire.

## 4. Mathlib : ressources consultées, non testées

Révision exacte du manifeste 187, indiquée en §1. Sources consultées :

- Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean :
  Matrix.det_mul, det_transpose, det_permute, det_permute',
  det_reindex_self, det_reindex, det_mul_row, det_mul_column,
  det_updateCol_add_smul_self, det_diagonal.
- Mathlib/LinearAlgebra/Matrix/SchurComplement.lean :
  Matrix.det_fromBlocks_one₁₁, det_one_add_mul_comm (Sylvester),
  det_add_mul.
- Mathlib/LinearAlgebra/Matrix/Adjugate.lean :
  Matrix.adjugate_fin_succ_eq_det_submatrix, mul_adjugate,
  adjugate_mul.
- Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean :
  Matrix.mul_nonsing_inv, nonsing_inv_mul, transpose_nonsing_inv.
- Mathlib/LinearAlgebra/Matrix/Block.lean : déterminants par blocs ;
  Mathlib/Data/Fintype/Order.lean consulté pour les indices.

Les auxiliaires précis pour l'ordre des sous-types, les signes des
permutations et certains développements restent à vérifier localement.
Pas de #check, compilation ni recherche exhaustive. Préférer les
résultats existants de Mathlib et de Théorie ; tout doublon découvert
ultérieurement devra être traité.

## 5. IX.J.3 — Théorème général de la matrice-arbre

### Conventions et énoncé principal

G=(V,E), V et E finis, numérotation explicite des sommets, B incidence
signée, c:E→K poids dans un anneau commutatif K,
L=B diag(c) Bᵀ. R,Q⊆V de même cardinal k. L(R|Q) supprime les lignes
de R et colonnes de Q, avec l'ordre induit et les deux ensembles
conservés identifiés à un même type de cardinal n-k. Les ensembles
R et Q sont ordonnés par la même numérotation des sommets.
F parcourt les forêts couvrantes dont chaque composante contient
exactement une racine de R et une de Q. La bijection π_F:R≃Q relie
les racines d'une même composante ; son signe est celui de la
permutation des rangs induite par les deux ordres.

det L(R|Q) = (-1)^(Σ pos(R)+Σ pos(Q)) · Σ_F sgn(π_F) ∏_{e∈F} c_e.

La formule est algébrique sans connexité ni positivité. R=Q donne le
théorème principal acquis ; les signes peuvent être négatifs et se
compenser. Deux identifications arbitraires des types d'indices des
lignes et colonnes ne sont pas interchangeables sans facteur de signe.
Réindexage simultané des sommets et changement d'ordre doivent être
distingués : le déterminant brut non principal n'est pas invariant par
deux permutations indépendantes.

### A — Fondations des mineurs signés (5)

- A1. Extraction des mineurs carrés pour deux ensembles distincts de lignes et de colonnes.
- A2. Numérotation cohérente des sous-ensembles et de leurs complémentaires.
- A3. Définition du facteur de signe des ensembles supprimés.
- A4. Transformation du déterminant sous permutation indépendante des lignes et colonnes.
- A5. Développement d'un déterminant augmenté de colonnes unitaires en fonction du mineur complémentaire signé.

### B — Forêts à deux ensembles de racines (6)

- B1. Caractérisation d'une forêt simultanément enracinée dans deux ensembles.
- B2. Existence et unicité de la correspondance entre les deux ensembles.
- B3. Bijection au sens mathématique et permutation associée aux ordres retenus.
- B4. Inversion de la correspondance en échangeant les deux ensembles.
- B5. Identité de la correspondance sur les racines communes.
- B6. Conservation sous réorientation des arêtes et réétiquetage compatible.

Réutiliser IsRootedForest et rootedSpanningForests ; aucune théorie
concurrente des forêts enracinées.

### C — Déterminants signés d'incidence (6)

- C1. Annulation du mineur d'incidence quand la partie d'arêtes ne réalise pas la forêt enracinée requise (cardinal intérieur fixé).
- C2. Valeur absolue 1 lorsque cette forêt est réalisée.
- C3. Différence de deux vecteurs unitaires reliés dans la forêt appartenant à l'image entière de son incidence.
- C4. Conservation du déterminant augmenté lors du remplacement d'une racine par une racine de la même composante.
- C5. Produit des deux mineurs d'incidence et signe de la correspondance des racines.
- C6. Transport de l'identité entière vers un anneau commutatif arbitraire.

Preuve envisagée : pour la forêt F, former les matrices carrées
M_R=[B_F|U_R] et M_Q=[B_F|U_Q], avec même ordre des colonnes d'arêtes
et colonnes unitaires finales ordonnées. Le développement selon les
colonnes unitaires donne le mineur complémentaire, affecté du signe
(-1)^(Σ pos(racines)+Σ pos(colonnes finales)). Une différence entre
vecteurs unitaires de racines appariées est somme signée de colonnes
d'incidence le long d'un chemin. Les remplacements de colonnes
unitaires par les vecteurs appariés ne changent pas le déterminant ;
le retour à l'ordre de Q introduit sgn(π_F). Comme le carré du
déterminant d'incidence vaut 1, le produit des deux mineurs possède
exactement le signe annoncé. Si l'une des deux conditions de forêt
échoue, le produit est nul. C1–2 se fondent sur l'indicateur entier
et le cardinal déjà établis ; ne pas refaire une induction sur les
feuilles. Ce traitement des signes reste à formaliser.

### D — Théorème pondéré de tous les mineurs (7)

- D1. Cauchy–Binet pondéré mixte pour deux matrices distinctes.
- D2. Mineur non principal du laplacien comme somme de produits de mineurs d'incidence.
- D3. Somme pondérée signée des forêts à deux ensembles de racines.
- D4. Théorème général de tous les mineurs sur anneau commutatif.
- D5. Raccordement exact aux mineurs principaux d'IX.J.2.
- D6. Spécialisation aux réseaux unitaires et aux entiers.
- D7. Invariance sous réorientation et symétrie par échange des ensembles supprimés.

Preuve : appliquer Cauchy–Binet à B_R C B_Qᵀ avec réindexages
cohérents, poids extraits des colonnes, sélectionner les forêts
simultanément enracinées, appliquer C5–6. Aucun besoin d'inversibilité.

### E — Relations avec les formes de transfert (5)

- E1. Interprétation forestière des cofacteurs du laplacien mis à la masse.
- E2. Expression des coefficients de son inverse sous hypothèse d'inversibilité.
- E3. Expression forestière des coefficients de transfert entre deux sources élémentaires.
- E4. Expression signée en termes de forêts couvrantes à deux composantes.
- E5. Compatibilité avec les rapports de résistance effective acquis en IX.J.2.

Pour g fixé et i,j≠g, l'entrée (i,j) de L_g⁻¹ est, sous τ≠0, le
quotient par τ du poids des forêts à deux composantes séparant g de
i et j (ces derniers dans la même composante). Le cofacteur correspondant
est le mineur supprimant {g,i} et {g,j}, avec le signe approprié.
Pour quatre sommets a,b,d,f, τ Z(a,b;d,f) =
Σ_F w(F) ε_F(a,b) ε_F(d,f), F forêt couvrante à exactement deux
composantes comptée une fois ; ε_F(a,b)=1_A(a)-1_A(b) pour une
composante A choisie. Le produit est indépendant de ce choix.
Déduire E3–4 par bilinéarité, cofacteurs et regroupement. Interprétation
électrique sous admissibilité ; E5 raccordement au cas source=mesure.

### F — Certificats scientifiques (5)

- F1. Deux sommets : mineur non principal négatif.
- F2. Racines communes aux deux ensembles.
- F3. Quatre sommets : deux correspondances de signes opposés, avec annulation éventuelle.
- F4. Réseau non connexe et familles de forêts absentes.
- F5. Racines vides ou complètes, réseau vide.

F3 : K4, R={0,1}, Q={2,3}, déterminant c02·c13−c12·c03 ;
avec poids unitaires, zéro malgré deux forêts admissibles. F5 :
R=Q=V donne 1 ; R=Q=∅, V non vide donne 0, V vide donne 1.
Ne pas confondre annulation par absence et annulation par signes.

**IX.J.3 : 34 objectifs (5+6+6+7+5+5).**

## 6. IX.J.4 — Théorème des courants de transfert

### Conventions matricielles

Réseau fini connexe, sommet de référence g, B_g incidence ancrée,
C=diag(c), conductances strictement positives pour l'interprétation
électrique, L_g=B_g C B_gᵀ. Trois matrices distinctes :

- Z=B_gᵀ L_g⁻¹ B_g, transfert de potentiel symétrique ;
- Y=CZ, courant physique (ligne f mesurée, colonne e source) ;
- P=C^(1/2) Z C^(1/2), projection euclidienne symétrisée.

Convention vérifiée dans WeightedTransferCoefficients.lean :
weightedCurrentTransfer c g e f = c_f * weightedPotentialTransfer c g e f.
Ainsi Y_fe = weightedCurrentTransfer c g e f ; Z est symétrique,
Y généralement non symétrique. L'élévation des conductances au demi-exposant
désigne la diagonale des racines carrées positives. Les mineurs principaux
sont inchangés si l'on adopte la convention transposée, mais pas les
entrées individuelles. Ne pas confondre image C·cutSpace et cutSpace.

### G — Matrices de transfert (5)

- G1. Représentation matricielle des coefficients de transfert de potentiel existants.
- G2. Représentation matricielle des coefficients de courant physique.
- G3. Relation Y=CZ et réciprocité pondérée.
- G4. Indépendance du sommet de référence sous hypothèses électriques.
- G5. Conjugaison diagonale signée sous réorientation.

Assemblage matriciel, pas de duplication des résultats scalaires.

### H — Projections sur les espaces électriques (8)

- H1. Y²=Y.
- H2. B_g Y=B_g (et divergence complète par somme nulle).
- H3. ker Y=espace des cycles.
- H4. im Y=espace des gradients pondérés C·cutSpace.
- H5. Orthogonalité pour le produit scalaire résistif ⟨x,y⟩_r=Σ_e x_e y_e/c_e.
- H6. I−Y projection complémentaire sur les cycles.
- H7. Projection symétrisée P, symétrie et idempotence.
- H8. Identification de la projection euclidienne sur l'espace des coupures dans le cas unitaire.

Preuve : L_g=B_g C B_gᵀ, identité d'inversion sous invertibilité,
B_g Y=B_g, Y agit identiquement sur C·im B_gᵀ ; complémentarité
et orthogonalité résistive par l'incidence et sa transposée. P est
conjuguée à Y par C^(-1/2), et projette sur C^(1/2)·cutSpace.
Réutiliser IncidenceDuality, ne pas introduire prématurément une
nouvelle théorie métrique générale. Le produit scalaire résistif
et les racines inverses requièrent c>0.

### I — Fondations déterminantales (5)

- I1. Développement de det(I+diag(x)M) en mineurs principaux.
- I2. Interprétation des coefficients multivariés de ce développement.
- I3. Perturbation multiplicative des conductances et laplacien correspondant.
- I4. Application de l'identité déterminantale de Sylvester.
- I5. Identité du polynôme perturbé des arbres et du déterminant de transfert.

Preuve : réutiliser développement diagonal du lot 187 (complément
des indices et poids), multiaffinité, monômes des parties, Cauchy–Binet
et Kirchhoff pondéré. Variables x_e, c'_e=c_e(1+x_e).
L'_g=L_g+B_g C diag(x) B_gᵀ ; factoriser L_g et utiliser
det(I+AB)=det(I+BA) (Mathlib). Identité fondamentale :

τ(c(1+x))/τ(c) = det(I+diag(x)Y).

Lire les deux développements comme polynômes multivariés, non comme
une simple égalité de valeurs sur un corps fini. La comparaison de
leurs coefficients donne J2. Cette voie algébrique est une adaptation
aux acquis 187, distincte de la preuve par contraction de Lyons–Peres.
Elle ne nécessite pas l'achèvement de Chaiken.

### J — Théorème pondéré des courants de transfert (7)

τ_S(c)=Σ_{T arbre couvrant, S⊆T} w_c(T), τ(c)=τ_∅(c).
Sous connexité et c>0 (ou, pour l'identité algébrique appropriée,
sur corps sous τ≠0), τ_S/τ=det Y[S,S]
=(∏_{e∈S}c_e) det Z[S,S]=det P[S,S] dans le cadre réel positif.

- J1. Somme pondérée des arbres contenant une partie prescrite d'arêtes.
- J2. Théorème pondéré général des courants de transfert.
- J3. Expression équivalente en mineurs des transferts de potentiel.
- J4. Expression équivalente en mineurs de la projection symétrisée.
- J5. Spécialisation entière aux réseaux unitaires : nombre d'arbres contenant S = nombre total × det Z[S,S].
- J6. Concordance avec le cas d'une seule arête acquis en IX.J.2.
- J7. Invariance du déterminant sous réorientation et réétiquetage des arêtes.

Ne pas introduire une mesure de probabilité autonome. La somme
normalisée finie porte tout le contenu recherché.

### K — Conséquences combinatoires et électriques (8)

- K1. Formule déterminantale pour des familles d'arêtes exclues.
- K2. Formule mixte pour des familles disjointes d'arêtes imposées et interdites.
- K3. Annulation des mineurs principaux associés à une famille cyclique.
- K4. Positivité stricte pour une famille indépendante du matroïde graphique.
- K5. Diagonale nulle pour les boucles et égale à 1 pour les ponts.
- K6. Bornes entre 0 et 1 pour les coefficients diagonaux.
- K7. Identité de corrélation à deux arêtes distinctes et inégalité correspondante.
- K8. Identité de Foster : somme des diagonales = |V|−1.

K1 : det(I−Y[D,D]). K2, A∩D=∅, U=A∪D :
(-1)^|D| det(Y[U,U]−diag(1_D)), par inclusion-exclusion et développement
diagonal. K3–4 : absence d'arbre contenant une famille cyclique,
extension d'une famille indépendante en base graphique, positivité
des poids. K5–6 : appartenance à aucun/tous les arbres, bornes de
la somme normalisée. K7 : pour e≠f,
τ_{e,f}/τ=(τ_e/τ)(τ_f/τ)−c_e c_f Z_ef² ; corrélation négative
à deux arêtes seulement. K8 : chaque arbre a |V|−1 arêtes,
sommer les résultats J6. Pas d'association négative générale.

### L — Certificats scientifiques (6)

- L1. Série pondérée : projection identité sur les arêtes.
- L2. Parallèles opposées et boucle : non-symétrie du courant physique.
- L3. Même réseau : symétrie, idempotence et mineurs de P.
- L4. Triangle : parties prescrites de cardinal 1,2,3.
- L5. Triangle pondéré symboliquement : vérification du théorème.
- L6. Arêtes simultanément imposées et interdites (familles disjointes).

L2, conductances 2,3 et boucle : Z=(1/5)[[1,-1,0],[-1,1,0],[0,0,0]],
Y=(1/5)[[2,-2,0],[-3,3,0],[0,0,0]]. P a diagonale 2/5,3/5,0
et entrées hors diagonale −√6/5 entre les deux parallèles ; mineur
de ces deux arêtes nul. L4 avec conductances unitaires : τ=3, chaque
arête 2/3, chaque paire 1/3, ensemble total 0. L5 : τ=xy+xz+yz,
deux arêtes imposées donnent produit correspondant/τ. Ensemble vide :
déterminant et proportion 1.

**IX.J.4 : 39 objectifs (5+8+5+7+8+6).**

## 7. Hypothèses, dépendances et difficultés

Identités de mineurs/sommes signées sur anneau commutatif ; poids
arbitraires, connexité non requise. Sommes pondérées sans positivité.
Identités normalisées avec inverse sous inversibilité du laplacien
réduit (et existence du sommet de référence). Interprétations
électriques, orthogonalité résistive et positivité : conductances
réelles strictement positives et réseau connexe. Les conductances
nulles peuvent rester admissibles dans certaines identités algébriques,
ou normalisées si support positif connexe ; ne pas extrapoler à
l'interprétation résistive totale. Boucles et parallèles conservées.
Aucune interprétation électrique déduite d'un inverse totalisé sans
hypothèses. Cas vide traité pour les mineurs, sans racine arbitraire
pour les arbres.

Dépendances prévisionnelles : A et B → C → D → E ; F certifie A–E.
G → H ; I utilise G et les acquis algébriques/polynomiaux 187 ;
I → J ; H permet J4 et ses conséquences métriques ; J → K ;
L certifie G–K. E fournit un raccordement complémentaire entre
les deux étapes sans dépendance de la preuve principale de J à D.
Difficultés : signes des mineurs et réindexations, comparaison des
coefficients multivariés, conventions de courant, hypothèses
d'interprétation électrique. Aucun découpage en missions établi.

## 8. Appréciation et suite

IX.J.3 complète les mineurs principaux et donne des expressions
forestières des transferts. IX.J.4 relie les déterminants, l'indépendance
graphique et les espaces électriques ; le cas à deux arêtes rejoint
historiquement les travaux B02. Fondations utiles à IX.K (réseaux
métriques entiers, groupes discriminants) et IX.L (matroïdes,
reconstruction), sans anticiper ces théories. Pas de réinterprétation
de T16 ni de développement original prématuré.

Différés : laplaciens non symétriques véritables, mesures déterminantales
générales, association négative générale, réseaux infinis, résultats
asymptotiques, réseaux euclidiens entiers et Torelli. Le périmètre
est celui approuvé, pas une revendication de totalité de toute la
littérature. Les contrôles proposés dans F et L sont attendus, non
des certificats déjà démontrés.

Total : 73 objectifs (34+39), 12 blocs A–L, dont 11 objectifs de
certificats. Il ne s'agit ni d'un quota de déclarations Lean ni d'un
nombre de missions. Production distribuée, expertise indépendante,
intégration et certification pourront être organisées ultérieurement
sous supervision ; maintenir les règles 116 et 125 et la méthodologie
en vigueur. Aucun découpage ni production engagés par le présent lot.
État scientifique certifié 187 inchangé. Aucun accès distant en
écriture, aucun commit ni publication. Attendre les instructions.
