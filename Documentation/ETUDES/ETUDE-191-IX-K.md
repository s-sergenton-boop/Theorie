# Étude 191 — IX.K : réseaux euclidiens entiers, discriminants et Jacobien

Programme de 77 objectifs approuvé explicitement par l'utilisateur après
présentation dans la conversation principale. Conservation exclusivement
documentaire. Aucun découpage en missions, aucune formalisation ni compilation.
Référence scientifique locale et publique : [bilan 190](../BILANS/BILAN-190.md),
[commit b179921267bf44b52c18d302d68c23869b6e4271](https://github.com/s-sergenton-boop/Theorie/commit/b179921267bf44b52c18d302d68c23869b6e4271).

## 1. État de référence et appréciation

401 modules Lean, 4038 déclarations auditées, 6209 constantes distinctes,
6239 occurrences, 3786 jobs ; aucun avertissement à examiner, anomalie
ou divergence signalés. IX.J.3 et IX.J.4 : 73/73 objectifs certifiés.
IX.J.4 : 39/39, 182 déclarations expérimentales traitées, 172 intégrées
(12 définitions, 160 théorèmes), 10 remplacées par réutilisation,
19 modules officiels. P1, P2, P3 et autorisation de publication acquis.
Lean 4.33.1 ; Mathlib verrouillée
0df444a360eaa60ab8c11dca51a86af692955474.

Observation documentaire : BILAN-190 mentionne le contrôle 134b
controle134-8ryhof_a (94 s, SHA256 699ce51e30ba4f08cb7606dec3c86d6d894e22694613b9fce202ad06d92d5615).
REPRISE, ETAT-REFERENCE, registre 190 et le rapport effectivement publié
désignent le contrôle ultérieur controle134-jfqrhrzd (59 s, SHA256
0886b951daf564003a692910524b37f9d03bd5726de9613cec95cad4eaa22d56).
Les effectifs concordent. Retenir le second comme référence publiée ;
la différence documentaire ne constitue pas une anomalie scientifique.
GitHub confirme la publication 190 ; les notes antérieures au push ne
constituent pas un état distant actuel. Pas de nouvelle certification.

IX.K fait converger l'algèbre entière, la combinatoire, l'électricité
et la géométrie des espaces d'arêtes acquises en IX.H–J. Conserver les
quatre étapes prévues, avec des dépendances communes ; ne pas
reconstruire des objets historiques. Tous les objectifs A–M ci-dessous
sont **attendus, non formalisés ni certifiés**. T15 et T16 restent des
objectifs scientifiques de long terme ; T16 n'est pas algorithmique.

## 2. Littérature effectivement consultée

### 2.1 Référence principale B27

R. Bacher, P. de la Harpe et T. Nagnibeda, The Lattice of Integral
Flows and the Lattice of Integral Cuts on a Finite Graph,
Bulletin de la Société Mathématique de France 125(2), 1997, 167–198.
[DOI 10.24033/bsmf.2303](https://doi.org/10.24033/bsmf.2303),
[texte publié Numdam](https://numdam.org/item/10.24033/bsmf.2303.pdf),
[version des auteurs](https://www.unige.ch/~tatiana/Publ/bhn123.pdf).

Lectures ciblées approfondissant l'étude 170 : définitions p. 170
(déterminant, covolume au carré, norme minimale quadratique,
réseau dual, intégralité, parité, groupe et forme discriminants) ;
propositions 1–2 (p. 171–172), 3–4 (p. 173), 5–6 (section 2),
8 (dualité planaire) ; lemme 1, §4, p. 179–181 et passages de
preuve (projection du réseau ambiant unimodulaire, quotient et
opposition des formes) ; lemme 2 et §5, p. 181–183 (bases
fondamentales et preuve des parties (i),(iii) des propositions
1–2) ; lemmes 3–4 et passages de preuve §6, p. 183–185 ;
passages de §7 (circuits et bonds, décomposition conforme,
minimum), §8 (dualité) et §9 (polygones, graphes à deux sommets
et arêtes parallèles). Pas de revendication de lecture exhaustive
de chaque preuve ou de toutes les sections.

Répartition : lemme 2 et propositions 1–2 (iii) → IX.K.1 ;
propositions 1–2 (i–ii), proposition 4 et lemmes 3–4 → IX.K.2 ;
lemme 1, propositions 3 et 8 → IX.K.3. Proposition 5, 2-isomorphie,
et proposition 6, Voronoï, réservées à IX.L.

**Réserve critique, lemme 3.** La preuve publiée p. 184 affirme
que l'union des supports des circuits couvre toutes les arêtes
parce qu'aucun sommet n'est de degré 1 ; même passage dans la
version des auteurs p. 14. Cette implication est fausse sans
exclusion des ponts : deux triangles reliés par une unique arête
ont tous leurs degrés au moins 2, mais leur pont n'appartient à
aucun circuit. Cela ne réfute pas l'énoncé du lemme 3 ; la
démonstration exige un traitement supplémentaire des ponts.
Distinguer ce cas du cas sans ponts et inclure ce réseau dans les
certificats. Ne pas importer l'implication fautive comme lemme.
Une composante de part et d'autre d'un pont, sous absence de
sommet de degré 1 dans le graphe, possède un circuit ; examiner
les décompositions et le sommet séparateur dans ce cas.

La proposition 4 concerne un graphe connexe sans boucle et sans
sommet de degré 1 ; les cas de réseaux nuls et petits graphes
exigent des conventions explicites. La non-séparabilité y est
l'absence de sommet séparateur, à distinguer d'autres conventions
de 2-connexité. Les propositions de norme minimale présupposent
implicitement l'existence de vecteurs non nuls.

### 2.2 Référence principale B28

F. Shokrieh, The Monodromy Pairing and Discrete Logarithm on the
Jacobian of Finite Graphs, Journal of Mathematical Cryptology
4 (2010), 43–57.
[DOI 10.1515/jmc.2010.002](https://doi.org/10.1515/jmc.2010.002),
[arXiv:0907.4764](https://arxiv.org/abs/0907.4764),
[texte publié](https://www.degruyterbrill.com/document/doi/10.1515/jmc.2010.002/pdf).

Lecture ciblée : §2, diviseurs, degré nul, diviseurs principaux,
lemmes 2.1–2.2 ; exemple 3.2 (inverse du laplacien réduit
prolongé par zéros) ; §3.2, (3.1)–(3.4), théorème 3.4,
définition 3.5, remarque 3.6 (non-dégénérescence et perfection),
proposition 3.7 ; annexe A, passages de bonne définition,
symétrie et non-dégénérescence. L'auteur considère des multigraphes
finis connexes non pondérés sans boucle. Extension compatible aux
boucles dans Théorie à justifier par incidence/laplacien nuls sur
une boucle. L'accouplement est symétrique, non alterné en général,
à valeurs dans Q/Z. L'application cryptographique et les calculs
algorithmiques ne sont pas retenus ; pas de lecture intégrale.

### 2.3 Perspective complémentaire

M. Baker et S. Norine, Riemann–Roch and Abel–Jacobi Theory on a Finite
Graph, Advances in Mathematics 215(2), 2007, 766–788.
[DOI 10.1016/j.aim.2007.04.012](https://doi.org/10.1016/j.aim.2007.04.012),
[arXiv:math/0608360](https://arxiv.org/abs/math/0608360).
Présentation générale et résumé seulement consultés lors de cette
étude. Situe diviseurs et Jacobien dans une théorie plus vaste ;
ne pas revendiquer une lecture approfondie de Riemann–Roch,
ni l'intégrer à IX.K.

## 3. Acquis validés — acquisition ciblée

Consultation GitHub en lecture seule au commit 190 : REPRISE.md,
METHODOLOGIE.md, BILAN-190, ETUDE-190-INTEGRATION,
ETUDE-170-BIBLIOGRAPHIE, PROGRAMME-IX-I-L, ETAT-REFERENCE,
Documentation/Audit/rapport.json, listings Fondations, Graphes,
Reseaux et GroupesCritiques, lake-manifest.json.

Sources pertinentes consultées directement (lecture ciblée, non
relecture exhaustive de chaque preuve) :

- Graphes/IntegerIncidenceLattices.lean : intCycleLattice (noyau
  entier de B), intCutLattice (image entière de Bᵀ),
  intCutLattice_of_realCut sous accessibilité, échange dual.
- Graphes/GroundedIncidenceLattices.lean : incidence_image_source_difference,
  reducedIncidence_surjective, noyau et image transposée.
- Graphes/IncidenceSpaces.lean : cycleSpace, cutSpace, rangs et dimensions.
- Graphes/IncidenceDuality.lean : orthogonalité, complémentarité,
  IsIncidenceDual et échange des espaces.
- Graphes/IncidenceUnimodular.lean : incidence_isTotallyUnimodular.
- Graphes/TreeDuality.lean : cycle_eq_zero_of_spanningTree_support,
  mem_spanningTrees_iff_reaches_card, complémentarité duale.
- Graphes/GraphicForests.lean et GraphicBasisExtension.lean :
  IsEdgeForest, indépendance équivalente à forêt, extension de bases.
- Graphes/GraphicRank.lean : rang graphique, rang d'incidence.
- Graphes/EdgeSeparations.lean, VertexSeparators.lean,
  EdgeVertexConnectivity.lean : séparations et connexité indexées.
- Graphes/ReducedIncidenceSpaces.lean : noyau et image transposée réduits.
- Reseaux/RestrictedNetworks.lean : reducedIncidence,
  unimodularité, Gram et carrés de mineurs.
- Reseaux/ForestEnumeration.lean : spanningTrees et Kirchhoff.
- Reseaux/TransferMatrices.lean, CurrentTransferProjection.lean,
  SymmetricTransferProjection.lean : matrices Z, Y, P,
  complément cyclique, idempotence, image, noyau et orthogonalité.
- Reseaux/GroupesCritiques/CriticalGroup.lean, CriticalGroupCard.lean :
  quotient ancré, polarClass, polarIndex, finitude et cardinal.
- Reseaux/GroupesCritiques/CriticalGroupDuality.lean :
  EdgeCriticalQuotient=(ℤ^E)/(Λ+N), edgeCriticalEquiv,
  criticalGroupChangeGround, IsIncidenceDual.criticalGroupEquiv.
- Reseaux/GroupesCritiques/CriticalEdgeClasses.lean :
  edgeClass et transport des classes polaires.
- Reseaux/GroupesCritiques/CurrentReductionCritical.lean :
  ordre polaire, index, dénominateurs et réduction.
- Fondations/IncidenceCokernel.lean : gramCokernelEquiv.
- Reseaux/GroundedIntegerSystems.lean : systèmes entiers et sources.
- Reseaux/TransferCoefficients.lean et TransferForms.lean :
  groundedTransfer, groundedTranspedance, sources équilibrées,
  symétrie, inverses et indépendance du sol.

Graphes/GraphicCircuits.lean non accessible au chemin essayé :
ne pas conclure à l'absence exhaustive d'une théorie des circuits.
Les deux réseaux entiers, leurs espaces, le quotient commun et le
groupe critique existent déjà ; seules les nouvelles structures
métriques, discriminantes et le Jacobien intrinsèque sont à produire.

## 4. Mathlib : ressources consultées, non testées

Révision exacte du manifeste 190 ci-dessus. Sources consultées :

- Algebra/Module/ZLattice/Basic.lean : IsZLattice (rang plein dans
  l'espace engendré ; discrétion à établir), ZLattice.module_free,
  module_finite, rank, bases de réseau et de son espace réel.
- Algebra/Module/ZLattice/Covolume.lean : ZLattice.covolume,
  covolume_eq_det, covolume_eq_det_mul_measureReal et changements
  de coordonnées. Raccordement effectif à la mesure euclidienne
  par base orthonormale à établir ; ne pas définir arbitrairement
  le covolume comme racine du déterminant.
- LinearAlgebra/FreeModule/PID.lean : Submodule.basisOfPid,
  smithNormalForm, liberté de type fini sans torsion.
- LinearAlgebra/Matrix/ToLinearEquiv.lean : Matrix.toLinearEquiv.
- LinearAlgebra/Matrix/Determinant/Basic.lean : det_mul,
  det_transpose, det_isEmpty, reindexages.
- LinearAlgebra/Matrix/BilinearForm.lean : conversions matrice/forme,
  nondegenerate_toBilin'_iff_det_ne_zero.
- Analysis/InnerProductSpace/PiL2.lean : EuclideanSpace,
  real_norm_sq_eq, inner_eq_star_dotProduct.
- Analysis/InnerProductSpace/Orthogonal.lean et Projection/Basic.lean :
  Submodule.orthogonal, mem_orthogonal, starProjection,
  orthogonalProjectionOnto et caractérisation.
- Topology/Instances/AddCircle/Defs.lean : AddCircle (1 : ℚ),
  coe_add, coe_neg, coe_zsmul, coe_eq_zero_iff, quotient additif
  rationnel par les multiples entiers de 1.
- GroupTheory/QuotientGroup/Basic.lean : équivalences de quotients.

Matrix.det_one_add_mul_comm (Sylvester) déjà vérifiée à cette
révision pendant l'étude 188 ; réutilisation prioritaire.
Algebra/Module/ZLattice/Dual.lean inaccessible au chemin testé ;
pas de conclusion d'absence exhaustive de théorie duale.
Autres chemins essayés sans succès : Topology/Instances/AddCircle.lean,
Algebra/Module/Submodule/Quotient.lean. Pas de #check ni compilation.
Les API précises restent à confirmer avant l'implantation.

## 5. Conventions scientifiques approuvées

Réseau non dirigé fini indexé G=(V,E), orientation auxiliaire,
incidence B porte +1 au tail et −1 au head (boucle : colonne nulle).
Λ=ker_ℤ B, N=im_ℤ Bᵀ, avec espaces réels correspondants.
Produit scalaire standard ⟨x,y⟩=Σ_e x_e y_e, non pondéré.
Les réseaux duaux vivent dans leurs espaces engendrés et non dans
tout l'espace ambiant. Le déterminant est celui d'une Gram de
base entière, positif et indépendant du choix de base ; il est
le carré du covolume euclidien. Réseau nul : déterminant 1.
Norme minimale quadratique m(L)=min_{x≠0}⟨x,x⟩ seulement lorsque
L contient un vecteur non nul. Éviter les valeurs artificielles
pour la maille d'un arbre et la connexité par arêtes d'un singleton.
Parallèles et boucles distinctes par indices, sans réduction au
graphe simple. Les identifications critiques nécessitent connexité,
sommet de référence lorsqu'il est utilisé, inversibilité justifiée.
Poids unitaires pour les formes entières ; des poids réels
arbitraires ne conservent pas nécessairement l'intégralité.

## 6. IX.K.1 — Théorie métrique des réseaux entiers (18)

### A — Structures euclidiennes et réseaux intégraux (6)

- A1. Réalisation des deux réseaux entiers dans l'espace euclidien des arêtes.
- A2. Caractérisation comme intersections des espaces réels avec les vecteurs entiers.
- A3. Intégralité des produits scalaires et positivité définie.
- A4. Discrétion et génération des espaces réels respectifs.
- A5. Orthogonalité et caractère supplémentaire des espaces engendrés.
- A6. Invariance métrique sous réorientation et réétiquetage compatible.

Réutiliser les objets historiques ; compléter les transports vers
EuclideanSpace et IsZLattice sans créer des définitions concurrentes.
L'égalité pour les coupures se fonde sur intCutLattice_of_realCut
et, si nécessaire, sur l'ajout d'un potentiel constant par composante.

### B — Bases fondamentales (7)

- B1. Unimodularité de l'incidence réduite restreinte à un arbre couvrant.
- B2. Vecteurs de circuits fondamentaux, indexés par les arêtes hors arbre.
- B3. Vecteurs de coupures fondamentales, indexés par les arêtes de l'arbre.
- B4. Identification aux circuits obtenus par adjonction d'une arête à l'arbre.
- B5. Identification aux coupures obtenues par suppression d'une arête de l'arbre.
- B6. Caractère de base entière des deux familles.
- B7. Rangs entiers et indépendance du choix de l'arbre couvrant.

Preuve envisagée (adaptation matricielle du lemme 2 de B27) :
pour un arbre T et son complément S, écrire l'incidence réduite
A=[A_T|A_S]. Le carré de det A_T vaut 1, par indicateur historique,
donc det A_T=±1. Poser H=A_T⁻¹A_S, entier. Les colonnes de
F=[−H;I] donnent une base du noyau ; les colonnes de C=[I;Hᵀ]
donnent une base de l'image transposée. AF=0, FᵀC=0.
Tout cycle entier est déterminé par ses coordonnées hors arbre ;
toute coupure entière par ses coordonnées sur l'arbre (A_Tᵀ
unimodulaire). Les rangs sont |E|−|V|+1 et |V|−1 en connexité.
Identifier combinatoirement les vecteurs, y compris les boucles
(circuit de longueur 1), plutôt que ne donner que des bases abstraites.

### C — Gram, déterminants et covolumes (5)

- C1. Gram indépendante du choix de base à congruence unimodulaire près.
- C2. Expressions des matrices de Gram fondamentales.
- C3. Égalité des déterminants des deux réseaux.
- C4. Identification à la complexité τ(G), nombre d'arbres couvrants.
- C5. Identification du carré des covolumes géométriques à τ(G).

FᵀF=I+HᵀH, CᵀC=I+HHᵀ ; identité de Sylvester :
det(I+HᵀH)=det(I+HHᵀ).
AAᵀ=A_T(I+HHᵀ)A_Tᵀ, det A_T²=1 et Kirchhoff donnent
det Λ=det N=τ. Covolume Λ=covolume N=√τ, avec la
mesure euclidienne effective de leurs espaces intrinsèques.
Cas de rang nul : Gram vide, déterminant 1, covolume 1.

## 7. IX.K.2 — Caractérisations métriques (18)

### D — Circuits et coupures minimales (6)

- D1. Circuits indexés, incluant boucles et cycles à deux arêtes parallèles.
- D2. Correspondance avec les dépendances graphiques minimales.
- D3. Vecteurs signés de circuits à coefficients −1,0,1.
- D4. Définition et caractérisation des coupures minimales (bonds).
- D5. Décomposition conforme de tout cycle entier en circuits orientés.
- D6. Décomposition conforme de toute coupure entière non nulle en coupures minimales orientées.

Conformité : pas de compensation de signes sur une arête, chaque
vecteur élémentaire respecte le signe du vecteur décomposé.
Pour D5, orienter le support suivant les signes du flot, extraire
un circuit orienté, soustraire son vecteur, récurrence sur Σ|x_e|.
Pour D6, potentiel entier, décomposition en indicatrices de
niveaux (différences emboîtées), puis raffinement des coupures
en coupures minimales de signe compatible. Démontrer les
décompositions, ne pas les présumer. Ne pas importer une
représentation simple qui efface parallèles et boucles.

### E — Parité et normes minimales (6)

- E1. Définition d'un réseau entier pair.
- E2. Λ pair ssi G biparti.
- E3. N pair ssi G eulérien (degrés pairs).
- E4. Existence et positivité du minimum quadratique d'un réseau non nul.
- E5. m(Λ)=maille du graphe, sous existence d'un circuit.
- E6. m(N)=connexité par arêtes, sous existence d'une coupure non vide.

x_e²≡x_e mod 2. Un circuit signé a carré de norme égal à sa
longueur. Bipartition ssi tous les circuits sont de longueur
paire (boucles exclues automatiquement). Les gradients des
indicatrices de sommets ont pour norme quadratique le degré
hors boucles ; ajouter deux pour chaque boucle ne modifie pas
la parité. Les bases et la polarisation entière permettent
d'étendre la parité aux sommes. Une coupure minimale a norme
quadratique égale à son cardinal. D5–6 fournissent les bornes
inférieures ; un circuit ou une coupure minimale de cardinal
minimal atteint la borne. Pour un arbre, Λ=0 : pas de minimum
quadratique non nul. Singleton : N=0, traiter séparément.

### F — Non-séparabilité et indécomposabilité orthogonale (6)

- F1. Décomposition orthogonale intrinsèque non triviale d'un réseau entier.
- F2. Décomposition des réseaux associée à un sommet séparateur.
- F3. Indécomposabilité orthogonale des vecteurs de circuits et de coupures minimales.
- F4. Non-séparabilité ssi indécomposabilité du réseau des coupures.
- F5. Équivalence correspondante pour le réseau des cycles, sous hypothèses appropriées.
- F6. Raccordement à la connexité du matroïde graphique, dans le périmètre de la proposition 4.

Lemme 4 : au sommet séparateur, les gradients des sommets
hors de celui-ci se répartissent en bases orthogonales des
composantes. Réciproquement, les bonds appartiennent chacun
à un facteur d'une décomposition orthogonale : un vecteur
à coordonnées 0,±1 décomposé en somme orthogonale entière
doit se décomposer sur supports disjoints ; la minimalité
l'interdit pour deux facteurs non nuls. En l'absence de
séparateur, les étoiles sont des bonds ; des sommets
adjacents ont produit scalaire non nul, donc même facteur ;
ils engendrent le réseau des coupures. Cas sans étoile non
nulle à traiter explicitement.

Pour le lemme 3, absence de boucle et de sommet de degré 1.
Distinguer ponts (voir réserve §2.1) ; un circuit ne traverse
jamais un pont. Dans le cas sans ponts, connexité du graphe
des circuits par supports partageant une arête ; une chaîne
de circuits peut être remplacée par une chaîne à produits
scalaires non nuls en utilisant une décomposition conforme
de la somme de deux circuits orientés dans le même sens
sur une arête commune. F3 et l'engendrement des cycles
interdisent alors deux facteurs orthogonaux non triviaux.
Vérifier rigoureusement le raccordement aux composantes
matroïdales et aux séparateurs ; ne pas importer le passage
fautif de B27 ni présumer l'équivalence pour graphes dégénérés.
Connexité matroïdale minimale seulement ; théorie générale
des séparations réservée à IX.L.1.

## 8. IX.K.3 — Groupes discriminants (17)

### G — Réseaux duaux et groupes discriminants (6)

- G1. Réseau dual dans l'espace engendré approprié.
- G2. Inclusion d'un réseau intégral dans son dual.
- G3. Construction de la base duale par la Gram.
- G4. Bidualité et représentation rationnelle du dual.
- G5. Groupe discriminant et identification au conoyau de Gram.
- G6. Finitude et cardinalité égale au déterminant.

L#={x dans span réel L | ⟨x,y⟩∈ℤ pour tout y∈L}.
Pour Gram K entière non singulière et coordonnées de base,
L#=K⁻¹ℤ^r. Dans ces coordonnées, D(L)=L#/L s'identifie
à ℤ^r/Kℤ^r par multiplication par K. Rationalité du
dual et formules par inverse rationnel ; établir le lien réel.
Réutiliser conoyaux, Smith et cardinalité historiques.

### H — Formes discriminantes et opposition des réseaux (6)

- H1. Accouplement discriminant à valeurs dans ℚ/ℤ.
- H2. Bonne définition sur les classes du quotient.
- H3. Symétrie, bilinéarité et non-dégénérescence.
- H4. Expression par l'inverse de Gram.
- H5. Identification des duaux aux images des projections orthogonales des vecteurs entiers.
- H6. Identification canonique des groupes discriminants des cycles et coupures.

b_L([x],[y])=⟨x,y⟩ mod ℤ ; en conoyau de Gram,
b_K([u],[v])=uᵀK⁻¹v mod ℤ. Si un représentant est orthogonal
à toutes les classes, la bidualité ou le test sur les
coordonnées unitaires donne son appartenance à L.
ℚ/ℤ = quotient additif (par ex. AddCircle (1:ℚ)),
pas un quotient d'anneau ; la bilinéarité est entière.

Au poids unitaire, P_N est la projection du lot 190 et
P_Λ=I−P_N sa complémentaire. Les projections rationnelles
se transportent vers les projections réelles.
P_N(ℤ^E)=N#, P_Λ(ℤ^E)=Λ# : inclusion par intégralité et
orthogonalité, surjectivité par prolongement des formes
entières au réseau ambiant (bases fondamentales, sous-matrices
identité, ou base adaptée à un sous-réseau saturé).
Ne pas se contenter de l'inclusion. Lemme 1 de B27.

### I — Groupes critiques et dualité (5)

- I1. Identification des deux discriminants au quotient entier commun des arêtes.
- I2. Compatibilité avec l'équivalence historique vers le groupe critique ancré.
- I3. Opposition des formes discriminantes sous cette identification.
- I4. Comportement des duaux et formes sous dualité d'incidence.
- I5. Compatibilité avec les classes d'arêtes et les isomorphismes critiques historiques.

D(Λ) ≃ ℤ^E/(Λ+N) ≃ D(N) ≃ K(G).
Surjectivité H5 ; noyau du quotient par projection égal
à Λ+N (saturation). Pour x,y entiers,
⟨P_Λx,P_Λy⟩+⟨P_Nx,P_Ny⟩=⟨x,y⟩∈ℤ.
L'identification canonique est donc une anti-isométrie :
b_Λ=−b_N, et non une isométrie généralement.
Sous IsIncidenceDual, échange des deux réseaux et signe
correspondant sur les formes critiques, avec transport
des indices et orientations. Réutiliser edgeCriticalEquiv
et les classes marquées ; pas de théorie générale du groupe
de Witt ni des formes quadratiques discriminantes.

## 9. IX.K.4 — Jacobien et monodromie (17)

### J — Diviseurs et Jacobien intrinsèque (5)

- J1. Diviseurs, degré et diviseurs de degré nul.
- J2. Diviseurs principaux et inclusion dans les diviseurs de degré nul.
- J3. Jacobien indépendant du choix de sommet de référence.
- J4. Identification canonique au groupe critique ancré.
- J5. Finitude, cardinalité et génération par les différences de sommets.

Div(G)=ℤ^V, deg(D)=Σ D(v), Div⁰=ker deg, Prin=im L,
Jac(G)=Div⁰/Prin. L=BBᵀ, signe positif cohérent avec
Théorie et Shokrieh. Restriction hors g et reconstruction
de la coordonnée en g par somme nulle ; image des
principaux identifiée à l'image du laplacien réduit
par soustraction d'une constante. Connexité pour
finitude et cardinal τ. Ne pas remplacer le groupe
critique historique.

### K — Accouplement de monodromie (7)

- K1. Indépendance du choix de m et du potentiel associé.
- K2. Bonne définition sur les classes du Jacobien.
- K3. Symétrie et bilinéarité.
- K4. Expression par l'inverse du laplacien réduit.
- K5. Expression par tout inverse généralisé rationnel du laplacien.
- K6. Non-dégénérescence et identification au dual des caractères rationnels.
- K7. Compatibilité avec la forme discriminante des coupures.

Pour D1,D2 de degré nul, choisir m>0 et f entier avec
mD2=Lf (finitude). μ([D1],[D2])=(Σ D1(v)f(v))/m mod ℤ.
Le potentiel rationnel est unique modulo constante ; le
degré nul élimine celle-ci. Changer les représentants de
diviseurs ajoute une quantité entière, par symétrie de L.
Pour L_g réduit, μ=D1,gᵀ L_g⁻¹ D2,g mod ℤ.
Pour inverse généralisé rationnel M vérifiant L M L=L,
μ=D1ᵀ M D2 mod ℤ ; utiliser Div⁰=image rationnelle de L.
Non-dégénérescence : si le représentant est orthogonal à
toutes les classes, tester les différences δ_v−δ_g pour
montrer les différences de coordonnées de son potentiel
entières. Normaliser en g ; le diviseur est principal.
La non-dégénérescence induit l'injection dans Hom_ℤ(Jac,ℚ/ℤ) ;
perfection via finitude et égalité des cardinaux, par
décomposition cyclique ou API existante. Voir Shokrieh
th. 3.4, rem. 3.6, prop. 3.7, annexe A.
Sous le quotient commun, l'accouplement des coupures
coïncide avec μ, celui des cycles est son opposé.
Laplaciens unitaires connexes ; boucle sans effet
sur L et donc sur Jac et μ : raccordement à établir.

### L — Coefficients de transfert et classes polaires (5)

- L1. Classes intrinsèques des différences de sommets et compatibilité polaire.
- L2. Monodromie entre deux classes polaires par les transferts rationnels.
- L3. Expression équivalente par transpedances entières.
- L4. Ordre polaire caractérisé par les dénominateurs de ses accouplements.
- L5. Compatibilité avec dualité et réduction des courants.

d_ab=δ_a−δ_b ; μ([d_ab],[d_cd])=Z(a,b;c,d) mod ℤ
et =T(a,b;c,d)/τ mod ℤ, avec T transpedance entière,
Z coefficient rationnel de transfert historique.
Non-dégénérescence : un entier n annihile une classe
si et seulement s'il annihile tous ses accouplements ;
il suffit de tester une famille génératrice. L'ordre
est le PPCM des dénominateurs des valeurs sur cette
famille, pas nécessairement le dénominateur de
l'auto-accouplement seul. Relier à polarClass,
polarIndex et CurrentReductionCritical sans redondance.
Pas d'algorithme de logarithme discret.

## 10. M — Certificats scientifiques (7)

- M1. Gram et déterminants du triangle et du cycle de longueur 4.
- M2. Échange des réseaux entiers du triangle et du dual à trois parallèles.
- M3. Réseau nul, arbre et sommet unique.
- M4. Deux triangles reliés par un pont et deux triangles partageant un sommet.
- M5. Boucle : facteur standard dans les cycles, contribution nulle aux coupures.
- M6. Formes discriminantes opposées du triangle, calcul exact.
- M7. Monodromie exacte et transport des classes polaires.

Valeurs attendues (non compilées) :
- triangle : τ=3, det Λ=det N=3 ; m(Λ)=3, m(N)=2 ;
  Λ impair, N pair, Jac cyclique d'ordre 3.
- cycle 4 : τ=4, m(Λ)=4, m(N)=2, deux réseaux pairs.
- deux sommets et trois parallèles : τ=3, m(Λ)=2, m(N)=3,
  dualité métrique avec triangle.
- arbre de trois sommets : Λ=0, N=ℤ², déterminants 1,
  Jacobien trivial, pas de minimum non nul dans Λ.
- pont joignant deux triangles : pas de sommet pendant,
  pont hors des circuits ; facteurs cycliques non triviaux
  et séparations ; ne pas confondre absence de sommet pendant
  et absence de pont.
- triangle : générateurs correspondants de D(Λ) et D(N)
  d'ordre 3, b_Λ=1/3 et b_N=μ=2/3 modulo ℤ ; somme nulle.
  Choix cohérent de générateurs par le quotient commun.

## 11. Dépendances, difficultés et périmètre

A→B→C ; D utilise les définitions historiques et B pour
les bases ; D→E,F. G utilise A–C et les conoyaux ;
H utilise G, les projections de Kirchhoff unitaires et
les bases fondamentales ; I utilise H et le quotient
historique des arêtes. J peut progresser en parallèle
sur les acquis critiques ; K utilise G–I et J pour
le raccordement discriminant ; L utilise K et IX.I.
Les certificats M contrôlent les résultats correspondants.

IX.K.2 est probablement la partie combinatoire la plus
exigeante (circuits indexés, bonds, conformité, ponts,
décomposition intrinsèque). IX.K.1 : covolume géométrique
et bases vraiment entières. IX.K.3 : saturation et
surjectivité du dual ; IX.K.4 : quotient et signe,
non-dégénérescence et transport exact des classes.
Aucune duplication systématique des acquis.

Les liens avec pavages sont intrinsèques : τ devient
déterminant de Gram, carré du covolume, ordre du
discriminant et du Jacobien ; les transpedances
deviennent des accouplements finis de classes.
Préparation de la reconstruction graphique, sans
anticiper T15/T16 ni réinterpréter T16 comme algorithme.

Différer : pondérations réelles générales des réseaux
entiers, groupe de Witt, formes quadratiques discriminantes,
Riemann–Roch, applications cryptographiques, 2-isomorphie
IX.L.2, Voronoï IX.L.3, tores jacobiens métriques et Torelli
IX.L.4. Jacobien fini distinct du tore jacobien réel.

## 12. Bilan du programme approuvé

IX.K.1 : 18 (6+7+5) ; IX.K.2 : 18 (6+6+6) ;
IX.K.3 : 17 (6+6+5) ; IX.K.4 : 17 (5+7+5) ;
certificats M : 7. Total 77 objectifs, 13 blocs A–M,
sans quota de déclarations ni nombre de missions imposé.

Maintenir la méthode en vigueur et les règles 116/125 ;
pas de modification de METHODOLOGIE.md. Production
distribuée et intégration à déterminer ultérieurement
sous supervision ; aucune mission préparée ni lancée.
Aucune modification Lean, aucun changement scientifique
ni technique, aucune compilation, aucun commit ni
publication. Référence 190 inchangée. Attendre instructions.

## Actualisation du 22 décembre 2026 — Lot 192

IX.K.1 : acquise et publiée au lot 191 (21/21 objectifs).

IX.K.2 : Mission020 intégrée et certifiée au lot 192 (20/20 objectifs, dont M4 et M5). P3 acquise le 22 décembre 2026. Les résolutions E6, F1 et F6 sont appliquées dans les sources officielles. La consolidation de B27 est documentée dans le registre patrimonial.

IX.K.3 et IX.K.4 : non engagées. Identification matroïdale générale de F6 différée à IX.L.2.

Voir [registre 192](ETUDE-192-INTEGRATION.md) et [bilan 192](../BILANS/BILAN-192.md).

## Actualisation — Mission022, futur lot 194

| Mission | Orientation | Objectifs intégrés |
|---|---|---:|
| Mission019 | IX.K.1 et M1–M3 | 21/21 |
| Mission020 | IX.K.2 et M4–M5 | 20/20 |
| Mission021 | IX.K.3 et M6 | 18/18 |
| Mission022 | IX.K.4 et M7 | 18/18 |
| **Total** | **IX.K** | **77/77** |

IX.K.4 : Jacobien intrinsèque, monodromie parfaite, inverses du laplacien, compatibilités discriminantes, classes polaires, ordres, indices et dualité d’incidence. Certificat triangulaire M7 intégré. Les adaptations patrimoniales P2 sont appliquées ; 158/158 correspondances nominales justifiées. Compilation incrémentale sans avertissement.

Les lots 191–193 constituent les acquis antérieurs publiés. La certification consolidée officielle de Mission022 est réussie ; P3 approuvée et publication du lot 194 explicitement autorisée le 22 décembre 2026. Les limites scientifiques approuvées sont maintenues ; IX.L non engagée.
