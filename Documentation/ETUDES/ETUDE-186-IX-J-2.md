# Étude 186 — IX.J.2 : théorie pondérée des arbres et des forêts

Date : 19 décembre 2026. Programme scientifique approuvé par l'utilisateur
après présentation détaillée dans la conversation principale.
Lot exclusivement documentaire. Référence scientifique inchangée :
[bilan 185](../BILANS/BILAN-185.md), publié au commit
[b7b3a68afd4c008b371e2a5bcaf458c1f3346b2f](https://github.com/s-sergenton-boop/Theorie/commit/b7b3a68afd4c008b371e2a5bcaf458c1f3346b2f).
328 modules, 3377 déclarations sélectionnées, 5338 constantes inspectées ;
aucun avertissement, anomalie ni divergence rapportés dans B-003.
Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

## 1. Statut et appréciation scientifique

IX.J.2 fait converger les théorèmes de la matrice-arbre et des forêts
enracinées déjà établis, la théorie des matroïdes graphiques et des
polynômes de Tutte (IX.H), et la théorie électrique pondérée (IX.J.1).
Le développement est justifié par la littérature, indépendamment de T15
et T16 ; ces derniers restent des objectifs scientifiques de long terme,
sans réinterprétation algorithmique de T16.

Les résultats proposés dans les blocs A–H sont **attendus, non formalisés
et non certifiés**. L'approbation porte sur leur périmètre et leur pertinence.
Aucune mission Lean, compilation, intégration ni publication n'est engagée
par la présente conservation. Les règles 116 et 125 demeurent applicables.
L'expérience distribuée antérieure ne constitue pas un changement durable
de méthodologie. Le mode de production et le découpage en missions restent
à déterminer sous supervision de l'utilisateur.

## 2. Littérature effectivement consultée

### 2.1 Kirchhoff (1847)
G. Kirchhoff, Ueber die Auflösung der Gleichungen, auf welche man bei der
Untersuchung der linearen Vertheilung galvanischer Ströme geführt wird,
Annalen der Physik und Chemie 72 (1847), 497–508.
[Traduction de D. H. Delphenich](https://www.neo-classical-physics.info/uploads/3/4/3/6/34363841/kirchhoff_-_laws_of_circuits.pdf).
Lecture ciblée du début de la traduction (lois électriques, description
du dénominateur commun des intensités, aperçu de l'argument par cycles).
La formulation originale en produits de résistances sur des ensembles
complémentaires des arbres est distincte de la formule moderne en
conductances. Ne pas attribuer directement la forme déterminantale
moderne à l'énoncé historique. Pas de lecture intégrale de l'original allemand.

### 2.2 Caracciolo–Jacobsen–Saleur–Sokal–Sportiello (B11)
S. Caracciolo, J. L. Jacobsen, H. Saleur, A. D. Sokal, A. Sportiello,
Fermionic Field Theory for Trees and Forests, Physical Review Letters 93
(2004), 080601. [DOI](https://doi.org/10.1103/PhysRevLett.93.080601),
[arXiv:cond-mat/0403271v2](https://arxiv.org/abs/cond-mat/0403271).
Relecture ciblée pp. 1–2, équations (1) (arbres pondérés), (2) (mineurs
principaux et forêts à racines prescrites), (3) (mineurs généraux et signes).
La contraction des racines ramène (2) à (1) dans le texte ; la preuve
proposée ici réutilise plutôt les acquis de Théorie sur Cauchy–Binet et
les indicateurs entiers. Poids entre deux sommets agrégés dans le texte,
indices d'arêtes distincts dans Théorie. Les forêts enracinées se distinguent
des forêts sans racines distinguées. Équation (3) et intégrales de Grassmann
hors périmètre immédiat. Pas de lecture exhaustive de l'article.

### 2.3 Sokal
A. D. Sokal, The multivariate Tutte polynomial (alias Potts model) for
graphs and matroids, [arXiv:math/0503607v1, 25 mars 2005](https://arxiv.org/abs/math/0503607).
Lectures ciblées : §2.3, (2.15)–(2.17), générateur des forêts couvrantes
maximales ; §4.3, suppression-contraction et rangs (4.16)–(4.19) ;
§6.1, proposition 6.1, (6.1)–(6.3), matrice-arbre ; §6.3,
(6.8)–(6.9), générateurs de systèmes d'ensembles et de bases de matroïdes.
Les bases du matroïde graphique d'un graphe connexe sont les arbres
couvrants ; dans le cas général, les forêts couvrantes maximales.
La spécialisation en 1 rejoint les acquis d'IX.H. Pas de construction
intégrale du Tutte multivarié ni étude de stabilité des polynômes à ce stade.

### 2.4 Chebotarev et Shamis
P. Chebotarev et E. Shamis, Matrix-Forest Theorems,
[arXiv:math/0602575v2, 2 novembre 2023](https://arxiv.org/abs/math/0602575).
Lecture ciblée §3, théorèmes 5 et 6 (p. 5 du PDF), lemmes 2, 3, 4
et preuve du théorème 3 (p. 7) : det(I+L) compte les forêts couvrantes
munies d'une racine par composante, pondérées ; les coefficients de
det(tI+L) regroupent les mineurs principaux correspondant à des ensembles
de racines de taille fixée. Les cofacteurs non principaux et résultats
sur l'inverse sont différés. Généralisation à des poids de racines
distincts dérivée de l'expansion diagonale du déterminant.

### 2.5 Lyons et Peres
R. Lyons et Y. Peres, Probability on Trees and Networks, Cambridge
University Press, 2016, [texte en ligne](https://rdlyons.pages.iu.edu/prbtree/book_online.pdf).
Lecture ciblée chapitre 4 : présentation du théorème pondéré de la
matrice-arbre, exercice 4.16 ; formule de résistance effective de
Kirchhoff (p. 106 dans le texte consulté), suppression et contraction.
Une arête non bouclée d'un réseau connexe à conductances positives
appartient à un arbre couvrant pondéré avec probabilité égale à sa
conductance multipliée par la résistance effective entre ses extrémités.
Retenir la forme non probabiliste à une arête, sans introduire de mesure
de probabilité ou de déterminant de familles d'arêtes.

### 2.6 Chaiken (B12), limite vers IX.J.3
S. Chaiken, A Combinatorial Proof of the All Minors Matrix Tree Theorem,
SIAM Journal on Algebraic and Discrete Methods 3(3) (1982), 319–329,
[DOI 10.1137/0603033](https://doi.org/10.1137/0603033).
Résumé éditeur consulté, démonstration intégrale non consultée.
Mineurs généraux, correspondance entre racines et signes : IX.J.3.

### 2.7 Lecture complémentaire
R. Gurau, V. Rivasseau et A. Sfondrini, Renormalization: an advanced overview
(2014), [prépublication](https://www2.mathematik.hu-berlin.de/publ/pre/2013/P-2014-01.pdf),
§2.2, p. 16, formule (2.12) et théorèmes 2.6–2.7 : calcul de
Cauchy–Binet, formule pondérée des arbres et des mineurs principaux.
Ce texte est une référence secondaire complémentaire, non une nouvelle
preuve à importer. Aucun code externe incorporé.

## 3. Acquis validés de Théorie

Consultation en lecture seule du dépôt au lot 185 : REPRISE.md,
METHODOLOGIE.md, bilan 185, programme IX.I–L, BIBLIOGRAPHIE.md, listings
Fondations/Graphes/Reseaux, lake-manifest.json et rapport d'audit publié.
Consultations ciblées des sources suivantes (ne vaut pas lecture exhaustive
de chaque preuve ou de l'ensemble de la bibliothèque).

| Source | Acquis pertinent |
| --- | --- |
| Fondations/CauchyBinet.lean | det_mul_eq_sum_indexSubsets, Cauchy–Binet rectangulaire sur anneau commutatif |
| Fondations/CauchyBinetGram.lean | det_mul_transpose_eq_sum_indexSubsets, minor_sq_eq_gram_subset, det_mul_transpose_eq_sum_gramSubsets |
| Graphes/RootedForests.lean | IsRootedForest, isRootedForest_iff_reachesBoundary_card, existence de sélection minimale |
| Reseaux/RestrictedNetworks.lean | restrictEdges, reducedIncidence, unimodularité, reducedLaplacian_restrictEdges_det_eq_minor_sq |
| Reseaux/RootedSelections.lean | ReachesBoundary, reducedLaplacian_restrictEdges_det_eq_indicator, rootedEdgeSelections |
| Reseaux/ForestEnumeration.lean | rootedSpanningForests, spanningTrees, spanningTrees_eq, reducedLaplacian_det_eq_card_rootedSpanningForests, rapports unitaires |
| Graphes/GraphicForests.lean | isEdgeBasis_iff_spanningForest |
| Graphes/GraphicTreeBases.lean | edgeBases, edgeBases_univ_eq_spanningTrees sous connexité |
| Graphes/GraphicMinorRanks.lean | rang des suppressions et contractions véritables |
| Graphes/GraphicTutte.lean | rankGenerating_zero_zero, tutteValue_one_one |
| Graphes/TutteMinors.lean | identités sur mineurs véritables |
| Reseaux/WeightedLaplacian.lean | weightedLaplacian, weightedReducedLaplacian_eq_gram, transport et compatibilité unitaire |
| Reseaux/WeightedReducedLaplacian.lean | positivité, singularité/non-singularité sous hypothèses électriques |
| Reseaux/EffectiveDeterminants.lean | reducedDet_singleton_eq_of_unitPotential, rapports déterminantaux unitaires |

Le résultat décisif est l'indicateur entier 0/1 d'une restriction de
cardinal intérieur, conjoint à la caractérisation des forêts enracinées.
Il évite une nouvelle démonstration inductive sur les feuilles.
Les sommes pondérées, leurs identités déterminantales et polynômes
multivariés, les générateurs de bases et de racines variables et les
rapports électriques pondérés constituent les lacunes identifiées dans
les sources consultées. Aucune revendication d'absence exhaustive
dans toute la bibliothèque.

## 4. Mathlib : ressources consultées, non testées

Révision exacte du manifeste 185 indiquée en tête. Sources consultées
par connecteur GitHub en lecture seule :

- LinearAlgebra/Matrix/Determinant/Basic.lean : Matrix.det_mul,
  det_transpose, det_diagonal, det_reindex_self, det_isEmpty,
  det_updateRow_add, det_updateRow_smul, RingHom.map_det.
- LinearAlgebra/Matrix/Determinant/Misc.lean : formules de mineurs et
  développements par ligne/colonne.
- Algebra/MvPolynomial/Basic.lean : X, monomial, prod_X_pow,
  coeff_prod_X_pow, coeff_sum, coeff_monomial.
- Algebra/MvPolynomial/Eval.lean : eval₂Hom, eval₂_prod, eval₂_sum.
- Algebra/MvPolynomial/Degrees.lean : degreeOf, degreeOf_le_iff.
- LinearAlgebra/Matrix/Charpoly/Coeff.lean :
  Matrix.charpoly_coeff_eq_sum_minors et coeff_det_one_add_X_smul_eq_sum_minors.
- Combinatorics/Matroid/Basic.lean : Matroid.IsBase, échange, cardinalité
  et extensionalité par les bases.

Le chemin ancien Data/MvPolynomial/Basic.lean a retourné 404 ; le
chemin Algebra/MvPolynomial/Basic.lean est accessible. Aucune recherche
exhaustive ni compilation de compatibilité. Réutiliser les familles
graphiques de Théorie, sans instancier prématurément une nouvelle structure
Matroid ; le pont général pourra être réexaminé en IX.L.

## 5. Conventions approuvées

G=(V,E), réseau fini indexé, boucles et parallèles admises ; S ⊆ V ensemble
de racines, c:E→R poids. w_c(A)=∏_{e∈A} c_e.
F_{G,S}(c)=Σ_{A∈rootedSpanningForests(G,S)}w_c(A).
τ_G(c)=Σ_{T∈spanningTrees(G,b)}w_c(T)=F_{G,{b}}(c), indépendant de b
lorsqu'un sommet est choisi. Ne pas introduire de valeur arbitraire pour
un arbre couvrant sur V vide sans racine choisie.

Sommes/produits sur demi-anneau commutatif, déterminants sur anneau
commutatif ; poids nuls et négatifs autorisés algébriquement. Pour les
interprétations électriques : réels, conductances strictement positives,
pôles distincts et accessibilité/connexité selon l'énoncé. Les variables
d'arêtes parallèles restent distinctes. Les boucles ont incidence nulle.
La forêt couvrante enracinée possède exactement une racine par composante ;
la forêt couvrante maximale non enracinée, base graphique, est un objet
différent ; choisir les racines peut multiplier les contributions.

## 6. Programme scientifique approuvé — résultats attendus

### Bloc A — Fondements des sommes pondérées (5)

- A1. Poids multiplicatif d'un ensemble d'arêtes, vide (=1), insertion.
- A2. Sommes pondérées des forêts/arbres via les familles existantes.
- A3. Spécialisation c=1 aux cardinaux historiques.
- A4. Morphismes de demi-anneaux et transport des indices.
- A5. Indépendance de la racine pour la somme des arbres.

### Bloc B — Cauchy–Binet pondéré (5)

- B1. Restriction des colonnes et multiplication diagonale.
- B2. det(A diag(c) Aᵀ)=Σ_{I⊆E, |I|=m} det(A_I)² ∏_{e∈I} c_e.
- B3. Version en déterminants de Gram des restrictions.
- B4. Application à l'incidence réduite.
- B5. Transport des indicateurs 0/1 entiers vers tout anneau commutatif.

Preuve : Cauchy–Binet rectangulaire sur (A diag(c)) Aᵀ, déterminant
multiplicatif, transposition, facteur diagonal et réindexage. Reconnaître
le carré du mineur d'incidence via la restriction unitaire de cardinal
intérieur, puis l'indicateur entier par changement d'anneau. Aucune
hypothèse de connexité, positivité ou inversibilité.

### Bloc C — Kirchhoff pondéré (7)

- C1. det L_{c,S}=F_{G,S}(c), sur anneau commutatif et tout S.
- C2. det L_{c,{b}}=τ_G(c), théorème pondéré de la matrice-arbre.
- C3. Récupération des théorèmes unitaires.
- C4. Nullité si une composante ne rencontre pas S, tous poids.
- C5. Non-négativité sous poids réels non négatifs.
- C6. Pour c>0, positivité des forêts iff accès à S ; des arbres iff connexité (b choisi).
- C7. Pour c≥0, positivité iff accès à S dans le sous-réseau des arêtes de poids strictement positif (singleton pour les arbres).

Preuve C1 : remplacer chaque carré de mineur par l'indicateur historique,
reconnaître les sélections enracinées et utiliser la bijection avec les
forêts structurelles, en conservant le produit des poids. C6–7 :
termes non négatifs, existence d'une forêt admissible à poids positif ;
la restriction au support positif est une opération combinatoire, pas
une définition de résistance physique pour conductances nulles.

### Bloc D — Polynômes multivariés (6)

- D1. P_{G,S}(X)=Σ_{A∈F_S}∏_{e∈A}X_e dans MvPolynomial E ℤ ;
  P_G(X)=P_{G,{b}}(X).
- D2. Évaluation dans les anneaux commutatifs.
- D3. Identité avec det du laplacien réduit à poids indéterminés.
- D4. Coefficients 1 pour les monômes carrés libres des familles admissibles, 0 sinon.
- D5. Multiaffinité et homogénéité des monômes, degré |V\S|.
- D6. Indépendance des variables de boucles et invariance par réorientation.

Preuve : D3 est C1 dans MvPolynomial E ℤ ; le monôme d'une partie a
pour exposant son indicatrice 0/1. Les indicatrices sont injectives sur
les parties ; le coefficient d'un monôme non admissible est nul.
D5 porte sur les monômes présents, sans imposer un degré total au zéro.

### Bloc E — Polynômes des bases graphiques (6)

- E1. B_{G,A}(X)=Σ_{T∈edgeBases(G,A)}∏_{e∈T}X_e.
- E2. Caractériser par les forêts couvrantes maximales de la restriction, même non connexe.
- E3. Sous connexité, B_{G,E}=P_G.
- E4. Coefficients, multiaffinité, homogénéité au rang graphique de A.
- E5. Évaluation en 1 = nombre de bases = T_{G|A}(1,1) (convention du Tutte historique).
- E6. Suppression-contraction avec transport des variables : ordinaire B_G=B_{G\e}+X_e B_{G/e} ; boucle B_G=B_{G\e} ; coloop B_G=X_e B_{G/e}.

Preuve E6 : séparer les bases contenant e et celles ne le contenant pas ;
dans le cas ordinaire transporter par suppression ou contraction (pour
cette dernière enlever e). Pour une boucle, aucune base ne la contient ;
pour un coloop, toutes la contiennent. Les identités de rang des vrais
mineurs et cardinalités de bases sont les dépendances historiques.
Ne pas confondre nombre d'arbres couvrants (zéro si déconnecté) et
nombre de bases (forêts maximales). Indices des mineurs à transporter
par les inclusions existantes, pas de réindexage implicite.

### Bloc F — Forêts matricielles à racines variables (6)

- F1. Somme sur toutes les familles enracinées, chaque choix de S compté distinctement.
- F2. det(M+diag(z))=Σ_{S⊆V} det M_{V\S,V\S} ∏_{v∈S} z_v.
- F3. det(L_c+diag(z))=Σ_{S⊆V} F_{G,S}(c) ∏_{v∈S} z_v.
- F4. Polynôme générateur conjoint en variables distinctes d'arêtes et de racines (p. ex. type E ⊕ V).
- F5. z≡1 : det(I+L_c)=Σ_{S⊆V}F_{G,S}(c), Chebotarev–Shamis, théorème 5.
- F6. Coefficient de t^k dans det(tI+L_c) = somme des poids des forêts à k racines.

Preuve F2 : développement multilinéaire en lignes (ou formule de Leibniz),
les termes où une ligne diagonale est choisie imposent que la permutation
fixe l'indice ; le signe restant est celui de la permutation restreinte.
Envisager réutilisation des résultats Charpoly/Coeff pour F6 ; F3 est
la substitution de C1 dans F2. Ne pas introduire les cofacteurs non
principaux. Une forêt sans choix de racines n'est pas comptée une seule
fois en général dans F5.

### Bloc G — Rapports électriques pondérés (5)

- G1. Identité det L_{c,{b}}=det L_{c,{a,b}}·flux du potentiel unitaire.
- G2. C_eff(a,b)=τ/Φ_{a,b}, c_e>0, a≠b, tout sommet rejoint au moins un pôle.
- G3. R_eff(a,b)=Φ_{a,b}/τ, mêmes hypothèses et pôles reliés.
- G4. Retrouver les rapports unitaires historiques.
- G5. Dans un réseau connexe c_e>0, pour une arête e non bouclée :
  Σ_{T∋e} w_c(T)=c_e R_eff(tail e,head e) τ.

Preuve G1 : adapter EffectiveDeterminants, bloc singleton et bloc intérieur,
équations de Dirichlet pondérées ; D=laplacien réduit hors {a,b} inversible
sous accès à cette frontière (ou identité d'élimination existante).
Remplacer les déterminants par C1–2 ; dénominateur Φ positif sous accès ;
τ positif si pôles reliés (et accès aux pôles). G5 : enlever e d'un
arbre qui le contient donne bijection vers les forêts à racines aux
extrémités de e ; réciproquement ajouter e réunit les deux
composantes, produit c_e. Utiliser G3 pour Φ=R_eff·τ. Peut aussi être
relié au comptage sur contraction. Aucune mesure probabiliste ni matrice
de projection ; pas de généralisation à une famille d'arêtes.

### Bloc H — Certificats scientifiques (5)

- H1. Série à deux arêtes x,y : τ=xy, Φ=x+y ; C_eff=xy/(x+y),
  R_eff=(x+y)/(xy) pour x,y>0 ; x=2,y=3 retrouve IX.J.1.
- H2. Parallèles opposées x,y et boucle z : P_G=x+y, F_{G,{a,b}}=1 ;
  indépendance de z.
- H3. Triangle x,y,z : P_G=xy+xz+yz, coefficients, homogénéité,
  suppression-contraction.
- H4. Deux composantes, chacune formée d'une arête x ou y : somme
  des arbres du réseau entier nulle, polynôme de bases xy, F_{G,S}=xy
  si S contient une racine dans chacune.
- H5. Sommet unique ; S vide et S=V ; matrice d'indice vide (det=1) ;
  arête séparatrice de poids nul. Pour V vide et S vide, la forêt
  vide contribue 1 ; pour V non vide et S vide la famille est vide.
  Pour S=V, seule la forêt sans arêtes contribue 1.

Ces valeurs sont des résultats mathématiques attendus, non des résultats
de compilation ou de calcul Lean.

## 7. Dépendances et difficultés (prévision)

A (faible) et B (moyenne) alimentent C (moyenne, résultat structurant).
D (moyenne), F (moyenne à élevée) et G (moyenne) se fondent sur C.
E (moyenne à élevée) utilise les monômes/coefficients de D et les rangs
et bases historiques ; ne dépend pas du théorème des racines variables F.
H dépend des résultats à certifier. Les difficultés prévues sont surtout
le réindexage des sous-types, les transports des variables des mineurs
et le développement diagonal. Le regroupement ultérieur des missions
n'est pas décidé par cette étude.

## 8. Périmètres différés et conclusion

IX.J.3 : mineurs non principaux, signes, théorème général de Chaiken ;
IX.J.4 : projections, courants de transfert pour familles d'arêtes,
éventuels aspects probabilistes. Extensions non prioritaires : Tutte
multivarié complet, stabilité/demi-plan, Grassmann et modèles statistiques,
résistances infinies avec poids nuls. Aucun développement propre
prématuré. Les 45 objectifs (5+5+7+6+6+6+5+5) sont approuvés ; ils ne
fixent aucun quota de déclarations Lean. Bloc F et G5 sont des extensions
classiques explicitement comprises dans l'approbation du programme.

La lecture des références a été ciblée ; aucune lecture intégrale
non effectuée n'est revendiquée. Le contrôle conceptuel et mathématique
préparatoire ne vaut pas validation formelle. Lot 185 toujours référence
scientifique publique et locale ; aucun fichier Lean ni METHODOLOGIE.md
modifié, aucune compilation ni publication. Attendre les instructions
de production et d'intégration de l'utilisateur.
