# Bibliographie scientifique commentée

Les identifiants B01–B30 sont stables. Les notices distinguent les passages effectivement consultés, les références simplement repérées et les appréciations critiques. Une mention ne vaut pas lecture intégrale. Les indications scientifiques historiques sont datées ; consulter [THEOREMES.md](THEOREMES.md) pour la synthèse actuelle.

## Index par domaine
- Fondations et dissections : B01–B04, B07, B09–B10.
- Algèbre, réseaux, arbres et bornes : B02, B07–B08, B11–B21.
- Ordres, simplicité : B02–B04, B22–B24 ; études 068, 085, 086, 114, 116, 117.
- Dualité, cartes, reconstruction : B02, B08, B24 ; études 093, 100, 108, 118, 119 ; [BILAN-119](Documentation/BILANS/BILAN-119.md) pour les dernières relectures B02 §4 et B08 §6.
- Références supplémentaires, API Mathlib et lectures complémentaires : conserver les notices chronologiques ci-dessous.

## Références et lectures consignées




## Sources fondatrices

### B01 — Max Dehn (1903)
*Über Zerlegung von Rechtecken in Rechtecke*, Mathematische Annalen 57, 314–332. DOI : https://doi.org/10.1007/BF01444289 ; notice https://geodesic.mathdoc.fr/item/MAN_1903__57_158100/ .
État : notice repérée ; texte original à étudier, notamment p. 319 signalée par B02. Rationalité / commensurabilité des dimensions. Comparer la démonstration originale à notre réseau agrégé. Ne pas attribuer à Dehn les détails de notre preuve Lean sans examen.

### B02 — R. L. Brooks, C. A. B. Smith, A. H. Stone, W. T. Tutte (1940)
*The Dissection of Rectangles into Squares*, Duke Mathematical Journal 7, 312–340. DOI : https://doi.org/10.1215/S0012-7094-40-00718-9 .
Copie : https://carlo-hamalainen.net/stuff/Brooks%2C%20Smith%2C%20Stone%2C%20Tutte%20-%20The%20dissection%20of%20rectangles%20into%20squares%20%281940%29.pdf
État : introduction et §1.1 consultés, images des p. 312–313 vérifiées ; passages textuels §1.2, §2.1, §4.4, §5.1–5.3 et §9.45 examinés ; pas de revue intégrale des preuves.
- Introduction : ordre, perfection avec non-trivialité, commensurabilité et existence de dissections parfaites.
- §1 : réseau polaire normal, arêtes associées aux carrés, sommets associés aux composantes connexes des bords horizontaux, conservation locale et polarité.
- §2 : conductances, matrices, cofacteurs, unicité et commensurabilité (2.14), réduction. §3 : arbres et déterminants, à étudier.
- §4 : reconstruction et dualité ; attention aux croisements, voir (4.4). §5 : composition (5.21), condition de connexité (5.23) et énumération. Le tableau §5.3 contient les deux rectangles réduits 32×33 et 69×61 d'ordre 9.
- §9, (9.45) : existence d'une infinité de dissections parfaites pour un rectangle à dimensions commensurables ; preuve à étudier. Ne pas confondre avec l'existence d'une dissection simple.

### B03 — C. J. Bouwkamp, A. J. W. Duijvestijn (1992)
*Catalogue of Simple Perfect Squared Squares of Orders 21 through 25*, EUT report 92-WSK-03, Eindhoven.
Notice et introduction reproduite : https://research.tue.nl/en/publications/catalogue-of-simple-perfect-squared-squares-of-orders-21-through-/ ; PDF https://pure.tue.nl/ws/portalfiles/portal/2120111/391207.pdf .
État : introduction reproduite sur le portail institutionnel consultée. Le texte définit la composition par un sous-ensemble rectangulaire strictement intermédiaire entre un élément et l'ensemble des éléments. Utile pour comparer directement IsComposite et IsSimple. Catalogue et conventions de représentation à étudier avant toute classification formelle.

### B04 — A. J. W. Duijvestijn (1978)
*Simple perfect squared square of lowest order*, Journal of Combinatorial Theory, Series B 25(2), 240–243.
Notice : https://research.utwente.nl/en/publications/simple-perfect-squared-square-of-lowest-order/ .
État : référence repérée ; article intégral non consulté lors de cette commande. Source à étudier pour l'ordre minimal des carrés parfaits simples et l'unicité annoncée par B03 ; ne pas considérer la minimalité ou la simplicité de notre certificat Lean comme démontrées.

## Développements et pistes complémentaires

### B05 — W. T. Tutte (1950)
*Squaring the square*, Canadian Journal of Mathematics 2, 197–209. https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/squaring-the-square/AFCF896FC8B53BE6FFA77BBEC9725F8F .
État : notice repérée. Pour constructions et approfondissement des réseaux ; lecture à programmer.

### B06 — C. Freiling, D. Rinne (1994)
*Tiling a square with similar rectangles*, Mathematical Research Letters 1, 547–558. https://doi.org/10.4310/MRL.1994.v1.n5.a3 .
État : repéré ; généralisation à des rectangles semblables, à étudier si utile. Ne pas confondre avec le problème de perfection.

### B07 — R. Kenyon (1996)
*Tiling a Rectangle with the Fewest Squares*, Journal of Combinatorial Theory, Series A. https://www.sciencedirect.com/science/article/pii/S0097316596901041 .
État : résumé repéré. Bornes sur le nombre de carrés pour des dimensions données, sans contrainte de perfection ; distinguer cet optimum de l'ordre minimal des pavages parfaits.

## Sources auxiliaires (non substitut aux publications)
- https://www.squaring.net/ : histoire, catalogues et codes de Bouwkamp ; contrôler les données par les publications.
- https://oeis.org/A014530 : notice et code du carré d'ordre 21 ; source secondaire de données, pas de preuve de minimalité.
- https://leanprover-community.github.io/mathlib4_docs/ : documentation Mathlib, vérifier la révision locale avant emploi.
- https://github.com/lefttosolve2/open-math-agents : ressource facultative proposée par l'utilisateur, non consultée pour 026.

## Travaux bibliographiques à venir
Lire B02 §§1–5 en détail : multigraphes, plongements, réseaux polaires, Kirchhoff, arbres couvrants, dualité, reconstruction, simplicité. Rechercher références spécifiques modernes (graphes planaires et cartes combinatoires, algèbre des réseaux, théorie spectrale, arithmétique des déterminants), comparer les cadres et inventorier Mathlib avant implémentation. Examiner ensuite B01, B03 et B04 selon les besoins. Les critères auxiliaires de certification doivent recevoir leur propre justification mathématique, sans leur attribuer une source non vérifiée.

<!-- theorie-027: revue scientifique 01 -->
## Revue scientifique 01 — réseaux et dissections (commande 027)
Lecture ciblée de B02, texte original : §§1.1–1.2 (p. 313–315), §2.1 (315–316), §3.1–3.3 (317–320), §4.1–4.4 (320–323), §5.1–5.3 (323–325), et terminologie de §7.1 (327–328). Texte et images de pages consultés ; pas de reconstruction intégrale des preuves ni de vérification exhaustive de l'énumération. Les renvois ci-dessous sont aux numéros imprimés, pas aux indices PDF.
- (1.11)–(1.14) : définition géométrique des réseaux polaires ; (1.21)–(1.23) : conservation et différences de potentiels. (2.14) : commensurabilité. (3.13) : formule pondérée des arbres couvrants. §3.3 : complétion et dualité polaire. (4.31), §4.4 : reconstruction et restriction liée aux croisements. (5.21)–(5.23) : composition et séparateurs ; §5.3 : exemples simples. §7.1 : conformalité et équivalence au sens historique, à distinguer du quotient de notre projet.
- B07 : lecture de la prépublication de Kenyon, https://arxiv.org/abs/math/9411215 (1994), §3 p. 4–5 ; version publiée JCTA 76 (1996), 272–291. Même construction par composantes horizontales ; résistance effective et rapport des nombres d'arbres couvrants. La formulation abrégée de la réciproque doit être lue avec les précautions de B02 §4. Les bornes concernent tous les pavages, pas seulement les parfaits.

### B08 — Norman Biggs (1969)
*Rectangulations*, Mathematical Proceedings of the Cambridge Philosophical Society 65, 399–408. https://doi.org/10.1017/S0305004100044376 .
État : extrait de l'éditeur consulté, article intégral non lu. Propose de tirer les matrices d'incidence duales directement de la dissection, et d'utiliser la formule d'Euler. Alternative algébrique importante à étudier avant le choix d'une théorie des plongements.

### Inventaire Mathlib (révision 0df444a360eaa60ab8c11dca51a86af692955474)
Sources publiques de cette révision effectivement consultées :
- Mathlib/Combinatorics/Graph/Basic.lean : Graph α β, IsLink, Inc, Adj, boucles et arêtes parallèles ; ensembles de sommets et arêtes dans des types ambiants.
- Mathlib/Combinatorics/SimpleGraph/Basic.lean : graphes simples sur type de sommets.
- Mathlib/Combinatorics/SimpleGraph/LapMatrix.lean : degMatrix, lapMatrix, positivité semi-définie, dimension du noyau et nombre de composantes.
- Mathlib/Combinatorics/SimpleGraph/Acyclic.lean : IsAcyclic, IsTree, sous-graphes couvrants acycliques maximaux.
- Mathlib/Topology/Connected/Basic.lean : connectedComponentIn, inclusion des ensembles connexes dans une composante.
Base des liens : https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/ puis le chemin indiqué.
Piste extérieure repérée, pas auditée : https://karlesmarin.github.io/papers/matrix-tree/ et https://github.com/karlesmarin/formalizations (théorème matrice-arbre pour graphes simples, à vérifier, pas une dépendance installée). Ne pas conclure de cet inventaire partiel à l'absence de théorie dans Mathlib ; inventaire local de fichiers et occurrences fourni au journal 027.

<!-- theorie-028: revue scientifique 02 -->
## Revue scientifique 02 — topologie et graphes d'intersection (028)
### B08 — complément à Biggs (1969)
Texte intégral retrouvé sur le site de l'auteur : https://normanbiggs.com/research-papers-to-1988 ; PDF https://img1.wsimg.com/blobby/go/7f7ecfb1-a576-4549-a811-5c6d704c80c5/downloads/M1969a.pdf?ver=1596551603550 . Lecture ciblée des §§2–7 (p. 399–407), images des p. 400, 402, 404–407 contrôlées ; pas de revue exhaustive des preuves. §2 : mineurs des matrices d'incidence, formule de Cauchy-Binet (2.5). §3 : dualité algébrique et théorème I. §4 : comptage d'Euler et séparation conventionnelle des coupes horizontales aux sommets de valence quatre (4.4–4.5). §5 : matrices des dissections et complétion. §6 : théorèmes III–IV, unicité algébrique et condition carrée ; normalisation géométrique nécessaire, notamment en présence de différences nulles. §7 p. 407 : interprétation du cofacteur par les arbres couvrants.
### B09 — M. Lasoń, P. Micek, A. Pawlik, B. Walczak (2014)
*Coloring Intersection Graphs of Arc-Connected Sets in the Plane*, Discrete & Computational Geometry 52, 399–415. https://doi.org/10.1007/s00454-014-9614-5 . Introduction (définition du graphe d'intersection) et §2 (union connexe par arcs si graphe d'intersection connexe) consultées en HTML. La notion de famille « simple » de cet article n'est pas celle des pavages simples. Le théorème général sur les composantes d'une famille finie de fermés connexes est notre synthèse déductive, pas un théorème attribué textuellement à B09.
### B10 — Romyar Sharifi, Point-Set Topology, chapitre 3
Notes universitaires, https://www.math.ucla.edu/~sharifi/notes/topology-ch03.html . §§3.1, lemme 3.1.6, proposition 3.1.9, définition 3.1.12 et lemme 3.1.13 consultés : séparation relative, réunions connexes avec point commun, maximalité des composantes et partition en composantes. Support pour la preuve générale proposée.
### Mathlib : API complémentaires (révision verrouillée)
Sources lues : Mathlib/Topology/Connected/Basic.lean, Mathlib/Combinatorics/SimpleGraph/Connectivity/Connected.lean ; base https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/ .
- IsConnected.iUnion_of_reflTransGen, IsPreconnected.iUnion_of_reflTransGen et variantes biUnion : le sens direct est déjà formalisé. IsPreconnected.transGen_of_iUnion donne une réciproque pour une couverture par ouverts ; ne pas l'appliquer telle quelle aux fermés.
- isPreconnected_closed_iff, IsPreconnected.subset_connectedComponentIn, connectedComponentIn_eq, connectedComponentIn_subset : outils de maximalité et séparation.
- SimpleGraph.Reachable, reachable_iff_reflTransGen, ConnectedComponent, connectedComponentMk, ConnectedComponent.eq ; quotient déjà fourni avec instance Finite si les sommets sont finis.
- isClosed_iUnion_of_finite : déjà utilisé dans notre Certificate.lean (021). Le contrôle 028 par #check vérifie les signatures effectivement disponibles localement. Pas de preuve nouvelle, pas d'audit nouveau. La recherche textuelle 027 n'a fourni aucune occurrence pour les mots-clés choisis ; ce n'est pas un résultat de non-existence dans Mathlib.

<!-- theorie-031: revue des fondations -->
## 031 — Complément à B02
Lecture ciblée du texte de B02 §8.1 (définition), (9.11), (9.39), (9.44) et (9.45). Pour des rectangles de même forme orientés de manière correspondante, comparer les côtés des pièces après mise à la même largeur. En (9.45), les auteurs utilisent des blocs disjoints de la suite de (9.44) pour remplir les cellules d’une grille entière. La construction de cette suite et ses estimations ne sont pas encore auditées intégralement. L’évitement fini et le raffinement ci-dessous dans THEOREMES.md sont des déductions proposées pour le projet.

<!-- theorie-032: audit des reseaux -->
## 032 — Mineurs du laplacien
### B11 — S. Caracciolo, J. L. Jacobsen, H. Saleur, A. D. Sokal et A. Sportiello (2004)
*Fermionic field theory for trees and forests*, https://arxiv.org/abs/cond-mat/0403271 . Lecture ciblée de « Combinatorial Identities », p. 1–2, formules (1) à (3). Graphe fini non orienté, poids des arêtes parallèles additionnés dans le laplacien. (1) arbres couvrants, (2) forêts couvrantes avec une racine prescrite par composante, (3) mineurs généraux signés. Cible pour T07, formule (2) à poids unitaires. Les auteurs indiquent une réduction par contraction des racines. Aucune vérification intégrale de la preuve.
### B12 — S. Chaiken (1982)
*A Combinatorial Proof of the All Minors Matrix Tree Theorem*, https://doi.org/10.1137/0603033 . Résumé de l’éditeur consulté seulement. Version orientée avec deux ensembles de sommets supprimés. Vérifier les conventions avant toute adaptation.

<!-- theorie-033: bilan critique -->
## 033 — Retour à B02
Relecture ciblée de (2.12)–(2.14) et §7.1 et passages suivants sur les paires conformes et équivalentes. Courant total fixé et cofacteurs pour la commensurabilité. Le projet normalise la tension aux bornes et utilise le réseau des niveaux. Les auteurs décrivent aussi des arrangements différents ayant les mêmes éléments réduits. Ne pas identifier leurs conventions à PackedTiling.Equivalent. Comparaison avec la preuve originale de Dehn encore ouverte.

<!-- theorie-034: choix A -->
## 034 — Composantes et sections
B02, §§1.1–1.2, (1.21)–(1.23), et B07, §3 du texte publié, relus pour les sommets et les arêtes. B02 identifie les deux sommes de courants à la longueur du segment intérieur. B07 garde les arêtes multiples. La restriction des sections à J est une preuve proposée dans le projet.
Sources Mathlib au commit 0df444a360eaa60ab8c11dca51a86af692955474, signatures lues dans Mathlib/Topology/ : Connected/Basic (IsConnected.image et prod), Connected/TotallyDisconnected (IsPreconnected.isDiscrete_iff_subsingleton), Separation/Basic (Set.Finite.isDiscrete), Compactness/Compact (isCompact_iUnion, IsCompact.image et prod), Order/Compact (bornes), Order/IntermediateValue (isConnected_Icc et eq_Icc_csInf_csSup_of_connected_bdd_closed).

<!-- theorie-039: sections locales -->
## 039 — Localisation de la conservation
B02 §1.2 (1.21) motive la conservation par segment. La version sur une partie mesurable J est une déduction du projet. Sources Mathlib lues à la révision verrouillée sous Mathlib/MeasureTheory/ : Measure/Real (measureReal_iUnion_fintype), Measure/Lebesgue/Basic (Real.volume_real_Icc_of_le), Measure/Typeclasses/NullSingletonClass (Ioo_ae_eq_Icc), OuterMeasure/AE (ae_eq_set_inter), Measure/MeasureSpace (measure_iUnion_congr_of_subset).

<!-- theorie-046: systemes entiers -->
## 046 — Conséquences arithmétiques de la comatrice
Références scientifiques déjà étudiées : B02 §§2.1 et 3, B07 §3, B08 §2, B11 formules (1)–(3). La première étape est une déduction algébrique générale, non une nouvelle preuve de ces résultats combinatoires. Sources Mathlib consultées au commit 0df444a360eaa60ab8c11dca51a86af692955474 : Mathlib/LinearAlgebra/Matrix/Adjugate.lean (adjugate_mul, map_adjugate), Mathlib/Data/Matrix/Mul.lean (mulVec_mulVec, smul_mulVec), Mathlib/Data/Rat/Lemmas.lean (Rat.den_dvd), Mathlib/Algebra/GCDMonoid/Finset.lean (Finset.lcm_dvd). Base : https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/ . Les signatures principales de la comatrice et de changement d’anneau ont été confirmées par le diagnostic local transmis avant 046. Pas de nouvelle définition de comatrice ni de PPCM.

<!-- theorie-049: revue variationnelle -->
## 049 — Résistance effective et principes variationnels
### B13 — P. G. Doyle et J. L. Snell (1984)
Random Walks and Electric Networks, version électronique du 5 juillet 2006 : https://math.dartmouth.edu/~doyle/docs/walks/walks.pdf . P. 51 (indice PDF 50) : principe de Thomson, preuve par annulation du terme croisé, exercice 1.3.11 (Dirichlet). Page originale contrôlée ; pas de lecture intégrale.
### B14 — A. Nachmias (2019)
Planar Maps, Random Walks and Circle Packing, LNM 2243, chapitre 2, https://doi.org/10.1007/978-3-030-27968-4_2 . Lecture HTML ciblée : §§2.1 et 2.4, existence et unicité (2.7–2.8), Thomson (2.28), Dirichlet (2.32). Réseaux pondérés connexes ; notre orientation de référence et nos arêtes indexées permettent une formulation matricielle, sans facteur 1/2 dans la somme sur E.
### B15 — F. Dörfler et F. Bullo (2013)
Kron Reduction of Graphs With Applications to Electrical Networks, IEEE TCAS-I 60(1), https://arxiv.org/abs/1102.2950 . Prépublication p. 1–2, équations (1.1)–(1.2) : complément de Schur et réponse frontière ; p. 2 contrôlée. Attention : les boucles de leur laplacien avec shunts ne sont pas les colonnes nulles de notre incidence. Résultats de fermeture de la réduction de Kron non étudiés en détail.
B07 : relecture ciblée de la prépublication https://arxiv.org/abs/math/9411215 , §3 p. 5, image contrôlée : rapport H/W, arbres et contraction des pôles, borne pour dimensions copremières.
Mathlib : source au commit 0df444a360eaa60ab8c11dca51a86af692955474, Mathlib/LinearAlgebra/Matrix/SchurComplement.lean, fromBlocks_eq_of_invertible₂₂, det_fromBlocks₂₂, autres identités par blocs repérées. API locale à contrôler ; inventaire de la résistance effective à compléter. Aucune conclusion de non-existence tirée d'une recherche partielle.

<!-- theorie-055: revue unimodularite -->
## 055 — Unimodularité totale (I.5)
B08 Biggs, Rectangulations (1969), DOI 10.1017/S0305004100044376 : relecture §2, pp. 399–400, image p. 400 contrôlée ; preuve par trois cas des mineurs d'incidence, puis Binet-Cauchy (2.5). Sa définition d'i-matrix exige deux entrées non nulles opposées par colonne ; notre convention inclut les colonnes nulles des boucles.
### B16 — A. Schrijver, A Course in Combinatorial Optimization
Notes de cours : https://www-users.cse.umn.edu/~reiner/Classes/Schrijver2004.pdf . Lecture ciblée §8.4, p. 145, théorème 8.4 et preuve (image de la page contrôlée). Même récurrence par développement d'une colonne ou dépendance des lignes. Pas de lecture intégrale. Les applications aux flots entiers ne sont pas l'objectif immédiat.
Mathlib au commit verrouillé 0df444a360eaa60ab8c11dca51a86af692955474 : LinearAlgebra/Matrix/Determinant/TotallyUnimodular.lean (définition, sous-matrices, transposition, réindexage, ajout de lignes unitaires), Determinant/Basic.lean (det_succ_column, det_fin_zero, det_eq_zero_of_column_eq_zero), Matrix/ToLinearEquiv.lean (exists_vecMul_eq_zero_iff). Recherche locale complémentaire, notamment Binet-Cauchy, non exhaustive ; aucun constat d'absence sur l'ensemble de Mathlib.

<!-- theorie-057: revue matrice-arbre -->
## 057 — Étude I.6 : mineurs principaux et forêts
B11 Caracciolo, Jacobsen, Saleur, Sokal, Sportiello, arXiv:cond-mat/0403271v2 : relecture pp. 1–2 (images vérifiées), équations (1) arbres, (2) forêts à une racine par composante, (3) mineurs généraux signés. Les poids entre deux sommets sont la somme des poids des arêtes les reliant ; spécialisation unitaire à notre modèle. La contraction des racines est signalée pour (2). B12 Chaiken, DOI 10.1137/0603033 : résumé éditeur seulement, pas de lecture intégrale. B08 §2, B02 §3 et B07 §3 déjà étudiés.
### B17 — Carles Marín Muñoz, Counting Trees Without Listing Them (2026)
https://karlesmarin.github.io/papers/matrix-tree/ ; DOI 10.5281/zenodo.20629746. PDF https://karlesmarin.github.io/papers/matrix-tree/matrix-tree-lean.pdf : lecture ciblée p. 5 (§4), p. 8 (§7), p. 10 (§9–10), images vérifiées. Cauchy-Binet par développement sur toutes les fonctions, suppression des non-injectives, regroupement par image et permutations. Mineur d'arbre simple via arêtes parentes et triangularité ; résultat annoncé pour graphes simples finis, pas pour forêts à plusieurs racines. Source examinée https://github.com/karlesmarin/formalizations/blob/main/Formalizations/LinearAlgebra/Matrix/CauchyBinet.lean : Matrix.det_mul_eq_sum_det_submatrix_mul_prod, fiberSum, det_mul_cauchyBinet ; anneau commutatif, types finis, ordre sur indices intermédiaires. En-tête Apache-2.0. Branche main non verrouillée, lean-toolchain affiché v4.35.0 : pas de compatibilité ni d'audit local établis, aucun code externe incorporé. Ne pas revendiquer de priorité historique.
### B18 — Formalisation Lean du traité de Darij Grinberg
https://github.com/facebookresearch/algebraic-combinatorics ; documentation https://faabian.github.io/algebraic-combinatorics/docs/AlgebraicCombinatorics/CauchyBinet.html : section Cauchy-Binet, signatures cauchyBinet, colsSubmatrix, rowsSubmatrix, det_mul_aux_nonsquare, sum_over_subset_eq_det_mul. Anneau commutatif, indexation Fin n/Fin m, somme powersetCard. Documentation examinée, pas de compilation ni audit local ni analyse exhaustive de licence. Aucun code importé. Comparaison avec B17 : même identité, regroupement différent. Inventaire Mathlib local à approfondir avant toute adaptation.

<!-- theorie-062: revue bornes et finitude -->
## 062 — Bornes arithmétiques et finitude
B07 : Kenyon, prépublication https://arxiv.org/abs/math/9411215 (1994), §3, p. 5 relue (texte et image) : résistance effective et rapport d'arbres couvrants, nombre d'arbres ≤ 2^n, borne logarithmique pour dimensions relativement premières. Ne pas confondre PGCD des dimensions et PGCD des côtés des pièces.
### B19 — Dmitri Fomin (2021)
*Elementary proof for the bounds of the complexity of a planar multigraph and the size of a prime rectangular squaring*, https://arxiv.org/abs/2103.10523. Lecture ciblée du résumé, théorème 2 (p. 3), passage de Cramer (p. 14), corollaire 4.1 (p. 15), texte et images. Borne t(G) ≤ c^n pour multigraphes planaires, c ≈ 1,8637065, racine positive de c³ − c² − 3 = 0 ; borne correspondante sur la taille primitive. Preuve par suppression/contraction, petits cycles, dualité et Euler. L'article emploie la primitivité des côtés ; ne pas assimiler aux seules dimensions copremières. Pas d'audit complet de la preuve ni de formalisation de la planéité. Piste différée. Attention à la convention de comptage pour graphes déconnectés (p. 3), notre spanningTrees exige connexité.
### B20 — Paul Perrier (2026)
*An Algebraic Approach to the Arithmetic of Square Tilings*, https://arxiv.org/abs/2605.01944v2, version du 8 septembre 2026. Introduction et énoncés des théorèmes 3 et 4, pp. 6–7, et application §4 examinés ; images pp. 6–7. Grille étendue, système matriciel, noyau de dimension 1, borne de dénombrement asymptotique et PPCM des dénominateurs ≤ 2^n pour normalisation d'une dimension à 1. Alternative par matrices d'intervalles totalement unimodulaires, pas de réutilisation de code ; preuve complète et extension multidimensionnelle non examinées. Résultats rapportés comme ceux de la prépublication. Choix proposé : ne pas reconstruire cette grille pour I.7 ; conserver la voie déjà établie par réseaux et déterminants. Aucun résultat de nouveauté revendiqué.

<!-- theorie-068: étude -->
### B21 — Olivier Bartheye et Guy Alain Narboni (2024)
Retour sur un exemple historique en Prolog III : le découpage d’un rectangle en carrés de tailles distinctes. Revue Ouverte d’Intelligence Artificielle 5, 95–119. https://doi.org/10.5802/roia.74 . Lecture ciblée §2.2, figure 2.1 et conclusion. Adjonction d’un carré et recherche par contraintes, sans transfert de certification du programme. Compléments B02, B05 (introduction), B08 §4 et portée des lectures B19–B20 dans ETUDE-068.md §8. Sources Mathlib à la révision du manifeste, voir §7.

<!-- theorie-069 -->
## 069 · II.1
B02 (5.22), obstruction par deux fils sans pôle dans la partie isolée, relue lors de la reprise. Extension auxiliaire à un flot signé arbitraire de divergence nulle sur S. Source Lean du projet, Reseaux/ThomsonPrinciple.sum_current_mul_flow (théorème Network.sum_current_mul_flow). Mathlib au commit du manifeste, Data/Finset/Card.lean (card_eq_one, card_eq_two) et Combinatorics/SimpleGraph/Connectivity/EdgeConnectivity.lean (IsEdgeReachable et IsEdgeConnected par suppression d’arêtes de Sym2 V). Cette dernière interface ne distingue pas les parallèles du réseau indexé.

<!-- theorie-070 -->
## 070 · II.2a
B02 (5.22), relecture du cas de deux fils entre les mêmes sommets. La convention des courants signés impose les valeurs absolues si les orientations sont inverses. Mathlib à la révision du manifeste, Data/Sym/Sym2.lean (eq_iff, ind, eq_swap), Combinatorics/SimpleGraph/Basic.lean (mem_edgeSet) et Connectivity/Connected.lean (reachable_iff_reflTransGen).

<!-- theorie-071b -->
## 071b · II.2b
B02 §1, lois de Kirchhoff (1.21)–(1.22) et §5 (5.22). Déduction propre à partir de 069 et 070. Mathlib à la révision du manifeste, Combinatorics/SimpleGraph/Finite.lean (mem_neighborFinset, degree), LapMatrix.lean (lapMatrix_mulVec_apply), Algebra/BigOperators/Group/Finset/Defs.lean (sum_bij, version additive de prod_bij) et Basic.lean (Finset.card_eq_sum_ones).

<!-- theorie-072b -->
## 072b · II.3
B02, §7.2, début relu pour distinguer la méthode des symétries de sous-réseaux et la présente déduction sur les automorphismes globaux. B13–B14, principe de Dirichlet, voir état de lecture antérieur. Preuve propre par Reseaux/DirichletPrinciple (energy_le_of_harmonic et energy_eq_iff_current_eq_of_harmonic), NeighborSums, SimpleSupport. Mathlib au commit du manifeste, Combinatorics/SimpleGraph/Maps.lean (Iso, map_adj_iff), Data/Sym/Sym2.lean (eq_swap), Finset.sum_bij déjà consulté en 071b.

<!-- theorie-073 -->
## 073 · II.4a
B02 §4.1 (4.11–4.14 et début de la preuve) sur la circulation et les courants nuls, §5.22 sur les obstructions. Le lemme de réduction est une déduction du projet, non une transcription de ces passages. Réemploi de RestrictedNetworks, NeighborSums, SupportSymmetry. Mathlib à la révision du manifeste, Algebra/BigOperators/Group/Finset/Basic.lean (sum_coe_sort, version additive de prod_coe_sort), Data/Finset/Card.lean (card_erase_of_mem et card_eq_one), Combinatorics/SimpleGraph/Finite.lean (degree_pos_iff_mem_support, degree_induce_support, pistes pour le décompte).

<!-- theorie-074 -->
## 074 · II.4b
B02 §5.22–5.23 sur les obstructions à la perfection et la minimalité, étude 068 §4. Déduction du projet sur réseaux abstraits unitaires avec sommets isolés possibles. Réemploi de 069, 070, 071b et 073. Sources Mathlib au commit du manifeste, Combinatorics/SimpleGraph/Basic.lean (mem_support, Adj.mem_support_left et right), Finite.lean (degree_pos_iff_mem_support), Data/Finset/Card.lean (card_le_one), Data/Nat/Find.lean (Nat.find_spec et Nat.find_min').

<!-- theorie-075b -->
## 075b · II.4c
Étude 068 §4, déduction du projet, en regard de B02 §5.22–5.23. Sources Mathlib au commit du manifeste, Combinatorics/SimpleGraph/DegreeSum.lean (sum_degrees_support_eq_twice_card_edges), Finite.lean (edgeFinset_card et degree_pos_iff_mem_support), Data/Finset/Card.lean (card_insert_le et card_erase_of_mem), Algebra/BigOperators/Group/Finset/Basic.lean (add_sum_erase, version additive de mul_prod_erase).

<!-- theorie-076 -->
### B22 — Cesar O. Aguilar (2019)
Strongly uncontrollable network topologies, https://arxiv.org/abs/1911.06398 . Lecture ciblée de la p. 4 du PDF, définition des jumeaux et observation sur leur transposition. Aucun résultat de contrôlabilité utilisé. Application à la rigidité électrique issue de 072b et de l’étude 068 §4. Mathlib verrouillée, Logic/Equiv/Basic.lean (swap_apply_left, swap_apply_right, swap_apply_of_ne_of_ne), Combinatorics/SimpleGraph/Maps.lean (Iso), Basic.lean (adj_comm), Finite.lean (neighborFinset), Data/Finset/Card.lean (card_le_three, eq_of_subset_of_card_le).

<!-- theorie-085: reprise critique -->
## 085 — Reprise critique
B02 : relecture ciblée (1.11)–(1.14) p. 314, (5.21), (5.23) et table pp. 323–324, (9.11), (9.24)–(9.26), (9.31), (9.39)–(9.45) ; images pp. 314, 323, 324, 338 vérifiées. Pas de revue exhaustive de la famille du §9.
### B23 — R. Sprague (1939)
Beispiel einer Zerlegung des Quadrats in lauter verschiedene Quadrate, Math. Z. 45, 607–608. Traduction anglaise consultée, deux pages : https://djm.cc/sprague.pdf . Construction de Stöhr et disjonction par divisibilité. Distinguer l'article de Sprague de 1940, J. reine angew. Math. 182, 60–64 (DOI 10.1515/crll.1940.182.60), texte intégral non obtenu.
### B24 — László Lovász (2019)
Graphs and Geometry, chapitre 6, §6.1, pp. 79–81 : https://page.math.tu-berlin.de/~felsner/Lehre/SemInter/Lovasz-Graphs-and-Geometry-Chapt6-2019.pdf . Texte, images et preuve du théorème 6.1 consultés ; quatre résolutions des croisements et reconstruction par balayage. Hypothèses relatives aux courants nuls et aux conventions de résolution à préciser avant adaptation.

<!-- theorie-086: étude des séparateurs -->
## 086 — Séparateurs
B02 §5.1–5.3, pp. 323–324, texte et images relus ; distinguer (5.23) sur parties du c-net et formulation moderne de 3-connexité. Van Lint et Wilson, A Course in Combinatorics, 2e éd., chapitre 32, DOI https://doi.org/10.1017/CBO9780511987045.034 : résumé éditeur lu, définition de k-connexité et partitions associées. Pas de lecture intégrale. Preuve directe par sections dans ETUDE-086.md : adaptation du projet, pas une transcription de B02. Mathlib : interfaces repérées localement en 085, diagnostic complémentaire 086.

<!-- theorie-087: accord III et séparateurs -->
## 087 — III.1a
B02 §4.4 et §5.2, pp. 323–324 : texte et images contrôlés de nouveau. (5.21) concerne une sous-partie raccordée à deux sommets ; (5.23) est une condition nécessaire sur les parties du c-net et de son dual. La perte d'une arête parallèle lors de la complétion simple et le prolongement de composantes à travers un croisement demandent des précautions pour la réciproque. Van Lint–Wilson, chapitre 32, résumé éditeur étudié en 086. Diagnostic local 086 : Mathlib/Combinatorics/SimpleGraph/Connectivity/Connected.lean (ConnectedComponent.supp, nonempty_supp, eq_of_common_vertex, mem_supp_congr_adj), Maps.lean (induce, induce_adj), Basic.lean (fromEdgeSet). Recherche textuelle de k-connexité sans résultat ; pas de preuve d'absence exhaustive. Le module emploie les interfaces existantes, sans nouvelle notion de chemin ni de composante.

<!-- theorie-088: III.1b -->
## 088 — III.1b
Cadre scientifique de 085–087 inchangé (B02 §5.2 ; connexité par suppression de sommets, van Lint–Wilson ch. 32). Déduction auxiliaire purement graphes : deux sommets adjacents retenus ne peuvent appartenir à des composantes distinctes. Sources Mathlib : documentation publique Connectivity/Connected et source publique demandée au commit verrouillé, Connected.map, connected_iff_exists_forall_reachable, ConnectedComponent.exact, connected_toSimpleGraph. La numérotation des lignes de la source publique diffère du diagnostic local 086 ; les signatures sont donc à confirmer par la compilation locale. Aucun nouvel objet mathématique, aucun code externe incorporé.

<!-- theorie-089: III.2 et III.3a -->
## 089 — III.2 et III.3a
Cadre scientifique de B02 §1 et §5.2, B08 et étude 086 inchangé. Les lemmes d'extrema et de voisinage sont des déductions auxiliaires propres au projet, non des énoncés attribués aux articles. Mathlib : documentation publique Mathlib/Data/Set/Finite/Lemmas.lean, signatures Set.exists_min_image et Set.exists_max_image consultées (https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Set/Finite/Lemmas.html) ; vérification à la révision locale par compilation. Réemploi de 087, ComponentNetwork, ComponentPaths et IntersectionGraph ; aucune dépendance nouvelle.

<!-- theorie-090: III.3b et III.4 -->
## 090 — III.3b–III.4
B02 §5.2 et étude 086 : cadre scientifique inchangé. La preuve par extrema, sections et projection est une déduction du projet, et non une transcription de (5.21). Mathlib : documentation publique de Topology/Connected/Basic (IsConnected.union, iUnion_of_reflTransGen, image), Topology/Compactness/Compact (isCompact_iUnion), Topology/Order/Compact (bddBelow, bddAbove), Topology/Order/IntermediateValue (eq_Icc_csInf_csSup_of_connected_bdd_closed), Order/Interval/Set/Infinite (Set.Ioo_infinite), Data/Set/Finite/Basic (Infinite.exists_notMem_finite), Topology/MetricSpace/Pseudo/Defs (Metric.mem_closure_iff), Combinatorics/SimpleGraph/Connectivity/Connected (Connected, reachable_iff_reflTransGen), Logic/Relation (ReflTransGen.mono) consultée ; signatures à vérifier par compilation à la révision verrouillée. Pas de nouvelle dépendance.

<!-- theorie-090b -->
## 090b — Maintenance technique
Documentation publique Mathlib, Topology/Connected/Basic : IsConnected.iUnion_of_reflTransGen, argument implicite s de type famille indexée (https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Connected/Basic.html). Signature locale à confirmer par compilation. Aucun changement de cadre scientifique.

<!-- theorie-090c -->
## 090c — API Mathlib
Source de la révision verrouillée effectivement consultée : https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Logic/Relation.lean ; ReflTransGen.mono, ligne 662 (numérotation à partir de zéro), de type r ≤ p → ReflTransGen r ≤ ReflTransGen p. Application aux deux sommets explicites, conforme au diagnostic local. Aucun changement de cadre scientifique.

<!-- theorie-091 -->
## 091 — Interfaces pour III.5
Cadre scientifique de 085–086 : B02 (5.21) et (5.23), condition nécessaire ; la preuve géométrique directe du projet a été validée en 090c. Les déductions de 091 utilisent les graphes induits de Mathlib et ne sont pas une transcription littérale de B02. Consultation des sources publiques demandées à la révision 0df444a360eaa60ab8c11dca51a86af692955474 : Mathlib/Combinatorics/SimpleGraph/Basic.lean (fromEdgeSet, edgeSet_fromEdgeSet, mem_edgeSet, not_isDiag_of_mem_edgeSet), Finite.lean (edgeFinset_card, card_edgeFinset_le_card_choose_two), Mathlib/Data/Nat/Choose/Basic.lean (choose_le_choose), Mathlib/Data/Finset/Card.lean (one_lt_card, exists_mem_notMem_of_card_lt_card, card_insert_of_notMem), Mathlib/Data/Sym/Sym2.lean (mem_diagSet, mk_isDiag_iff). La compilation locale à la révision verrouillée reste l'autorité sur les signatures. Aucune nouvelle hypothèse de planéité.

<!-- theorie-093 -->
## 093 — B08 et dualité
Biggs, Rectangulations, DOI 10.1017/S0305004100044376 ; PDF auteur https://img1.wsimg.com/blobby/go/7f7ecfb1-a576-4549-a811-5c6d704c80c5/downloads/M1969a.pdf?ver=1596551603550 . Texte et images pp. 402–406 (indices PDF 3–7) contrôlés. §3 définition et preuve du théorème I (mineurs complémentaires), §4 décompte et scission, §5 incidence et signes de la complétion, §6 théorème III. Pas de révision exhaustive de la reconstruction. Voir ETUDE-093.md pour adaptations et limites. Inventaire local Mathlib Matrix/Rank, Matrix/ToLin, Dimension/RankNullity, BilinearForm/Orthogonal ; signatures à vérifier avant implantation.

<!-- theorie-094c -->
## 094c — Interfaces IV.1
ETUDE-093 et B08 §3 demeurent le cadre scientifique. 094 a échoué avant installation : éliminateurs de quotient et noncomputable. 094b a corrigé les erreurs de preuve avec ConnectedComponent.lift/ind/sound, mais une commande omit placée après le commentaire documentaire a provoqué une erreur syntaxique ; 094c corrige ce placement et retire une variable de section inutilisée. 094c utilise ConnectedComponent.lift/ind/sound, selon la documentation publique Connectivity/Connected, et conserve les mêmes énoncés. Diagnostic 093b : sources locales Matrix/ToLin, Matrix/Rank, Dimension/Finrank, SimpleGraph/Connectivity/Connected et Finite. Réutilisation de Matrix.mulVecLin, LinearMap.ker/range, ConnectedComponent et finrank. Documentation publique Matrix/Rank consultée pour rank_transpose (https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Rank.html) ; seule la compilation locale contrôle la révision verrouillée.

<!-- theorie-095b -->
## 095b — IV.1b–IV.2
Cadre scientifique approuvé : B08 Biggs, Rectangulations (1969), §3, pp. 402–403, étudié en 093 ; distinction entre matrices duales classiques et extension aux réseaux à boucles. Pas de nouveau choix conceptuel. Sources Mathlib au commit verrouillé 0df444a360eaa60ab8c11dca51a86af692955474 consultées : Algebra/Module/Submodule/Lattice (mem_bot R), Combinatorics/SimpleGraph/Connectivity/Connected (Preconnected.subsingleton_connectedComponent et Connected.nonempty), SetTheory/Cardinal/Finite (Nat.card_eq_one_iff_unique). Le nom card_connectedComponent_eq_one_iff utilisé en 095 est absent de Connected.lean à cette révision. Compilation locale nécessaire. Réutilisation de ThomsonPrinciple pour la positivité réelle.

<!-- theorie-096a-confirmation-095b -->
## 096a — IV.3, complémentarité des arbres
B08, Biggs, Rectangulations (1969), §3, pp. 402–403, théorème I et preuve relus sur les images originales : complémentation des sélections de colonnes non singulières, égalité des cofacteurs. Notre preuve envisagée par noyaux et connexité réutilise IV.1–IV.2 et les forêts de I ; adaptation, pas une transcription littérale. URL : https://img1.wsimg.com/blobby/go/7f7ecfb1-a576-4549-a811-5c6d704c80c5/downloads/M1969a.pdf?ver=1596551603550 .

<!-- theorie-096c -->
## 096c — IV.3
B08 Biggs, §3, théorème I, p. 402–403, étudié en 096a. Preuve adaptée aux espaces d’incidence et aux forêts de Theorie ; pas de nouvelle convention. Diagnostic local 096a : RestrictedNetworks, RootedForests, ForestEnumeration et Finset.card_bij, card_compl, mem_compl. Source Mathlib au commit verrouillé, Algebra/BigOperators/Group/Finset/Basic.lean, prod_coe_sort (to_additive sum_coe_sort) et prod_subtype, consultée en 096c ; remplacement de la réécriture en échec en 096b. Aucun changement mathématique.

<!-- theorie-097-bilan-IV -->
## 097 — Bilan et perspective géométrique
B08 Biggs, Rectangulations (1969), §§4–5, p. 403–405, images originales relues : (4.4) décompte des croisements via Euler, (4.5) scission horizontale, p. 405 annulation signée des contributions aux incidences et complétion (5.1). Décompte alternatif par coins et extrémités proposé dans ETUDE-093 et BILAN-097, non attribué textuellement à Biggs. Relecture ciblée, pas de révision exhaustive de la reconstruction. Aucun choix V encore approuvé.

<!-- theorie-098-accord-V -->
## 098 — V.1
B08 Biggs, p. 405–406, images originales contrôlées : matrices augmentées (colonnes extérieures de signes opposés), théorème II, (5.3) et (6.1). Preuve combinatoire envisagée via IV.3, partition des arbres selon présence de none. Mathlib au commit verrouillé, Data/Finset/Option.lean consulté : insertNone, eraseNone, mem_eraseNone, card_insertNone, map_some_eraseNone, insertNone_eraseNone. Aucune affirmation géométrique nouvelle.

<!-- theorie-099b-installation -->
## 099b — V.1b–c
Suite de B08 Biggs §5–6 (lecture 098) ; preuve combinatoire de partition et complémentation, sans nouveaux résultats géométriques. Mathlib au commit verrouillé : Data/Finset/Option.lean (map_some_eraseNone, insertNone_eraseNone, card_insertNone), Data/Finset/Card.lean (card_bij, card_pair, card_filter_add_card_filter_not), Data/Fintype/Card.lean (card_subtype_compl), Data/Finset/BooleanAlgebra.lean (mem_compl).

<!-- theorie-100-confirmation-099b -->
## 100 — Biggs §4
B08, Rectangulations (1969), pp. 403–404, images originales relues : (4.1) et (4.2) (Euler), (4.3) et (4.4) (degrés), (4.5) (scission). Notre preuve candidate par coins et extrémités est une adaptation distincte. Lecture ciblée, voir ETUDE-100.md.

<!-- theorie-107-installation -->
- 107 : B08 (Biggs 1969, §4, pp. 403–404) ; formalisation candidate de la relation de dénombrement par doubles comptages directs, méthode distincte de la preuve par Euler. Voir ETUDE-100.md.

<!-- theorie-108-confirmation-107 -->
## 108 — Biggs §4, convention de scission
B08 pp.403–404, images originales relues : (4.4), (4.5), scission horizontale des croisements de degré quatre, sans perturbation géométrique. Preuve V.2 distincte validée en 107. Voir ETUDE-108.md.

<!-- theorie-111-preparation -->
## 111 — B08, §5
N. Biggs, Rectangulations (1969), p. 405, https://doi.org/10.1017/S0305004100044376 ; PDF auteur https://img1.wsimg.com/blobby/go/7f7ecfb1-a576-4549-a811-5c6d704c80c5/downloads/M1969a.pdf?ver=1596551603550, pp. 404–405 relues. Incidences haut/bas et droite/gauche, produit aux quatre coins extérieurs, complétion par colonnes opposées. Notre preuve par germes factorise les coefficients, plutôt que d’énumérer les configurations. Mathlib : Connected.lean vérifié dans la révision verrouillée ; Fintype.sum_option consulté dans la documentation publique.

<!-- theorie-113-confirmation-112b -->
- 113 : relecture B02 §4 pp.320–322, B08 §6 pp.406–407 et B24 §6.1 pp.79–81 (images originales) ; analyse comparative et proposition VI dans BILAN-113.md.

<!-- theorie-114-etude -->
## 114 — Séparateurs et planéité
B02, pp.314, 323–324, (1.11–1.14), (5.21–5.23) : texte et images originaux examinés ; dessin polygonal, séparations de parties du réseau et condition nécessaire à la simplicité. La caractérisation via scissions partielles est proposée dans ETUDE-114, non attribuée à B02.
Diestel, Graph Theory, 3e éd., §§4.5–4.6, théorèmes 4.5.1, 4.6.3, prop.4.6.2 et exercice 33 : texte ciblé, image p.105 contrôlée. https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/0/72768/files/2020/02/Reinhard_Diestel2005III.pdf
Tutte, Combinatorial Oriented Maps, extrait éditeur consulté : https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/combinatorial-oriented-maps/72E1AF415AAA832A8B084A2BC61B2B4F . Jeff Erickson, Planar Graphs, notes repérées, pas de lecture intégrale : https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/09-planar-graphs.pdf .
Mathlib PR #16074 : https://github.com/leanprover-community/mathlib4/pull/16074 , historique consulté, fermée sans fusion le 24/09/2026. Projets repérés (pas d’audit ni d’import) : https://github.com/jtraverso/planar-list-colouring et https://github.com/walidelkersh/zonal-graphs .

<!-- theorie-116-candidat -->
## 116 — Séparations et géométrie des familles
Références déjà étudiées : B02 §§5.1–5.3, B08 §4, ETUDE-086 et ETUDE-114. Les déductions 116 sont propres au projet. Mathlib à la révision verrouillée : Combinatorics/SimpleGraph/Connectivity/Connected.lean (Reachable, reachable_iff_reflTransGen, Connected, ConnectedComponent.supp, reachable_of_mem_supp) ; SetTheory/Cardinal/Finite.lean (Nat.card_le_card_of_surjective). Réemploi des sources locales communiquées de III, V, 115b ; pas de dépendance nouvelle.

<!-- theorie-117-candidat -->
## 117 — Réciproque
Suite de B02 §5 et B08 §4 (lectures antérieures décrites dans ETUDE-114/116). Déduction du projet, sans revendication de priorité. Mathlib au commit verrouillé, Topology/Connected/Basic.lean (IsPreconnected.subset_connectedComponentIn), Data/Finset/Card.lean (one_lt_card, card_le_two) : signatures consultées.

<!-- theorie-118-candidat -->
## 118 — Plongements
B02 §1 et Diestel §4 déjà étudiés (ETUDE-114) ; Erickson, Computational Topology, 09-planar-graphs, 2023, https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/09-planar-graphs.html (définition des dessins). Mathlib révision verrouillée, Topology/Constructions/SumProd.lean : Continuous.prodMk. La contraction horizontale explicite est notre technique de preuve ; pas d’attribution à B02. Nouvelle ouverture du PDF B02 infructueuse.

<!-- theorie-119-candidat -->
119 : Tutte (1979), Combinatorial Oriented Maps, DOI 10.4153/CJM-1979-091-3, texte/images pp. 986–988, §§1–3 et 2.1, 3.1–3.4 ; Erickson Surface Maps (2020), convention entrante et réalisation par polygones. Voir ETUDE-119 pour l’adaptation sortante, la preuve par sommes et API Mathlib.

<!-- theorie-120-transition -->
120 : relecture ciblée des images B02 §4 pp. 320–322 et B08 §§5–6 pp. 405–407 ; liens et comparaison dans BILAN-119. Reconstruction algébrique envisagée, non formalisée ; ne pas assimiler normalisation et récupération exacte des réseaux.

## Étude 128 — T14
B02, pages 330–338, §§8–9, figures 12–13, (9.21)–(9.45) : relecture rapportée dans [ETUDE-128-T14](Documentation/ETUDES/ETUDE-128-T14.md). B23, traduction Sprague 1939, deux pages relues ; texte intégral de Sprague 1940 non obtenu. Adaptation géométrique et arithmétique proposée, sans revendication de nouveauté bibliographique. 129 : pas de nouvelle lecture externe revendiquée.

### B14 — complément de lecture 140
A. Nachmias (2019), *Planar Maps, Random Walks and Circle Packing*, chapitre 2, pp. 11–31, [texte éditeur](https://doi.org/10.1007/978-3-030-27968-4_2). Parties effectivement consultées : §2.1 (déf. 2.1–2.3, cor. 2.7 et première preuve de 2.8), §2.2 (déf. 2.12), passage « Network Simplifications » (2.23–2.25 et preuves). Lois série/parallèle pour conductances positives, convention de signe opposée à celle de Theorie. Application aux réseaux unitaires indexés, y compris cas dégénérés, dans [ETUDE-140](Documentation/ETUDES/ETUDE-140.md). Pas de lecture intégrale nouvelle.

## B04 — complément 142
A. J. W. Duijvestijn (1978), [article original](https://ris.utwente.nl/ws/files/7045055/Duijvestijn78simple.pdf), pp. 240 et 242 (images effectivement relues : figure 1, code de Bouwkamp, complexité 75 264, facteur 336, côté 112 et figure 3). La recherche exhaustive historique n’est pas reproduite. Critère géométrique par coins : preuve préparatoire propre à 142, aucune attribution ou nouveauté bibliographique revendiquée. Le code source [Mathlib.Tactic.NormDet](https://raw.githubusercontent.com/leanprover-community/mathlib4/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Tactic/NormDet.lean) au commit verrouillé a été consulté (lignes 7–15, 26–42, 43–84). Voir [ETUDE-142](Documentation/ETUDES/ETUDE-142.md).

## Lecture ciblée 143
Rotation systems : [MathWorld, Rotation System](https://mathworld.wolfram.com/RotationSystem.html), définition et principe de rotation, extrait accessible consulté ; comparaison avec la convention sortante de Theorie et la lecture 119 de Tutte (1979), non relue intégralement ici. [Mathlib Cycle.Basic au commit verrouillé](https://raw.githubusercontent.com/leanprover-community/mathlib4/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/GroupTheory/Perm/Cycle/Basic.lean), lignes 43–191 consultées : SameCycle, sameCycle_pow_right, SameCycle.exists_nat_pow_eq. Aucun ajout de dépendance.

## Lecture 144 — B02
§9.2, pp. 334–335, figure 12 et (9.21)–(9.26), relus sur les pages originales. Indice historique décalé de 1 par rapport à `wideTiling`. La formule imprimée (9.22) du côté inférieur est à lire en cohérence avec b_r=q−a_r (signe déjà discuté dans ETUDE-128). Le résultat proposé sur le PGCD des côtés est distinct de la divisibilité du PGCD des dimensions mentionnée dans B02.

## IX.E.1 — lecture 146
Richard P. Stanley, Smith normal form in combinatorics, JCTA 144 (2016), 476–495, https://math.mit.edu/~rstan/papers/snf_survey.pdf : §2.3 et §3 consultés (th. 2.4 et 3.1). Dino Lorenzini, Smith normal form and Laplacians, JCTB 98 (2008), 1271–1300, DOI 10.1016/j.jctb.2008.02.002 : résumé uniquement, texte à lire ultérieurement.

## 154 — Références proposées pour T15, T16, IX.G et IX.H

Sélection communiquée par l'utilisateur ; titres et liens consignés sans lecture nouvelle ni vérification bibliographique externe à ce stade. Ne pas attribuer de théorème précis avant lecture ciblée. B08, Norman Biggs, *Rectangulations*, est déjà référencé et étudié ; aucun doublon ajouté.

- B25 — James Oxley, [Matroid Theory](https://www.math.ens.psl.eu/~benoist/refs/Oxley.pdf) : cadre matroïdal, rang, mineurs, dualité.
- B26 — Victor Reiner, [Lectures on Matroids and Oriented Matroids](https://www-users.cse.umn.edu/~reiner/Talks/Vienna05/Lectures.pdf) : matroïdes orientés et signes.
- B27 — Bacher, de la Harpe, Nagnibeda, [The lattice of integral flows and the lattice of integral cuts on a finite graph](https://www.numdam.org/item/BSMF_1997__125_2_167_0) : réseaux entiers et dualité.
- B28 — Farbod Shokrieh, [The monodromy pairing and discrete logarithm on the Jacobian of finite graphs](https://www.degruyterbrill.com/document/doi/10.1515/jmc.2010.002/pdf) : accouplement de monodromie.
- B29 — Brendan McKay, [Isomorph-Free Exhaustive Generation](https://www.sciencedirect.com/science/article/pii/S0196677497908981) : génération sans isomorphes.
- B30 — Brinkmann et McKay, [Fast generation of planar graphs](https://users.cecs.anu.edu.au/~bdm/papers/plantri-full.pdf) : génération planaire.
 
Lectures antérieures de IX.E : voir ETUDE-146–152 (notamment Stanley). Pour 154, preuve de naturalité directement dérivée des équivalences déjà formalisées en 152d ; pas de nouvelle attribution bibliographique.

## IX.H.1 — lecture préparatoire 160, reprise 163
B25 : James Oxley, Matroid Theory, 2e éd. (2011), pp. 11–12 (§1.1, exemple 1.1.8 et passage sur les circuits de taille 1 et 2) et p. 21 (§1.3, axiomes R1–R3 et théorème 1.3.2), texte ciblé consulté dans le PDF déjà référencé. Voir ETUDE-163. Les preuves du projet partent de l'incidence et du rang déjà établi, plutôt que d'introduire d'emblée les cycles combinatoires. Documentation publique Mathlib consultée (Matrix.Rank et FiniteDimensional.Lemmas, finrank_span_range_col/ancien alias, rank_le_card_width, finrank_sup_add_finrank_inf_eq) ; fichier brut de la révision verrouillée inaccessible lors de cette lecture, signatures à confirmer par compilation.

## Reprise après 169 — lot documentaire 170
Voir [étude bibliographique comparative](Documentation/ETUDES/ETUDE-170-BIBLIOGRAPHIE.md) : B02, B08, B11, B12, B25, B27 et B28 complétés par des lectures ciblées et des références nouvelles, avec limites d'accès et pistes différées. Voir [étude IX.I](Documentation/ETUDES/ETUDE-170-IX-I.md) : B02 §§2, 5, 6, Sherman–Morrison et Woodbury (notices, originaux non obtenus), Henderson–Searle (rapport Cornell §§2–4), API de Mathlib vérifiée sur la révision verrouillée. Pas de nouvelle numérotation B à ce stade ; les statuts historiques ci-dessus sont conservés.

## IX.I.2 — lecture ciblée 173
R. de Jong et F. Shokrieh, *Metric graphs, cross ratios, and Rayleigh's laws*, Rocky Mountain J. Math. 52 (2022), no 4, 1403–1422, [article publié](https://par.nsf.gov/servlets/purl/10425770), [prépublication](https://arxiv.org/abs/1810.02638). Introduction (théorème B et (1-1)–(1-3)), déf. 6.1, lemme 6.2, prop. 8.1, th. 8.2 et preuve consultés dans le texte publié. Spécialisation unitaire et preuve adaptée : [étude 173](Documentation/ETUDES/ETUDE-173.md). Référence [11] de l'article non consultée ; pas de revendication de priorité.

## IX.I.2–3 — relecture ciblée 174
B02, p. 316 après (2.14), définition de la réduction et du débit réduit ; pp. 325–326, (6.11)–(6.16), texte original consulté. Le PGCD des courants complets est distinct de celui des dimensions primitives. Voir [étude 174](Documentation/ETUDES/ETUDE-174.md) et les réserves d'ETUDE-170-IX-I ; pas de nouvelle lecture intégrale.

## Lot documentaire 184 — préparation IX.J.1
[Étude IX.J.1](Documentation/ETUDES/ETUDE-184-IX-J-1.md) : Doyle–Snell (B13), §1.3, Thomson, exercice 1.3.11 et §1.4 ; Lyons–Peres (2016), chap. 2, §§2.1–2.4, (2.7)–(2.10), exercice 2.13 et monotonie de Rayleigh ; de Jong–Shokrieh (2022), §§3–6, (3-1), déf. 4.3 et prop. 5.2. Lectures ciblées des textes, références, liens, limites et objectifs mathématiques détaillés dans l'étude. Pas de nouvelle numérotation B ni de revendication de lecture intégrale ou des originaux historiques. Acquis validés au bilan 183 ; résultats pondérés attendus non validés. Conservation documentaire seule.

## Lot documentaire 186 — IX.J.2, lectures ciblées
[Étude IX.J.2](Documentation/ETUDES/ETUDE-186-IX-J-2.md).
Kirchhoff (1847), début de la traduction Delphenich (lois et dénominateur
en résistances) ; Caracciolo et al. (B11), pp. 1–2, (1)–(3) ;
Sokal arXiv:math/0503607v1, §§2.3, 4.3, 6.1 (prop. 6.1 et (6.1)–(6.3)),
6.3 ((6.8)–(6.9)) ; Chebotarev–Shamis arXiv:math/0602575v2, §3,
th. 5–6, lemmes 2–4 et preuve du th. 3 ; Lyons–Peres, chap. 4,
formule de résistance effective, suppression-contraction et ex. 4.16 ;
Gurau–Rivasseau–Sfondrini, §2.2, p. 16, th. 2.6–2.7 et (2.12).
Chaiken (B12), résumé éditeur, preuve intégrale différée à IX.J.3.
Références et liens précis, limites de lecture et ressources Mathlib
à la révision verrouillée dans l'étude. Acquis 185 distincts des
45 résultats attendus approuvés. Pas de nouvelle numérotation B,
aucune revendication de lecture intégrale ou compilation.

## Intégration 187 — IX.J.2

Intégration fondée sur les lectures ciblées de l’étude 186 et les missions expertisées P2. Voir [registre 187](Documentation/ETUDES/ETUDE-187-INTEGRATION.md) et [bilan 187](Documentation/BILANS/BILAN-187.md). Aucune nouvelle lecture externe revendiquée, aucune nouvelle numérotation B.

## Lot documentaire 188 — IX.J.3–4, lectures ciblées
[Étude conjointe 188](Documentation/ETUDES/ETUDE-188-IX-J-3-4.md).
Chaiken (B12), DOI 10.1137/0603033, résumé éditeur et passages numérisés (forêts, racines, parité, annulation) ; Wagner, Combinatorics of Electrical Networks, §I, th. 7 et passages sur Cauchy–Binet ; Burton–Pemantle (1993), introduction, th. 4.2, passages de preuve et cor. 4.4 ; Lyons–Peres (2016), chap. 4 §4.2, (4.3)–(4.8) et attribution historique du cas à deux arêtes à B02 ; Lyons (2003), section 2, (2.1)–(2.2), passage section 8 ; de Jong–Shokrieh (2022), §§7C–7D, th. 7.8, (7-1)–(7-2). Références, liens, limites de lecture, hypothèses et ressources Mathlib verrouillée dans l'étude. Pas de nouvelle numérotation B, ni revendication de lecture intégrale ou compilation. Acquis 187 distincts des 73 résultats attendus.

## Intégration 189 — IX.J.3

Intégration fondée sur les lectures ciblées de l’étude 188 et les six missions Mission017A–F expertisées P2. Théorème pondéré des mineurs quelconques de Chaiken dans le cadre non dirigé, cofacteurs forestiers, inverses et formes de transfert. Voir le [registre scientifique 189](Documentation/ETUDES/ETUDE-189-INTEGRATION.md). Aucune nouvelle lecture externe revendiquée, aucune nouvelle numérotation B. IX.J.4 reste hors périmètre.

## Lot documentaire 191 — IX.K, lectures ciblées

[Étude 191](Documentation/ETUDES/ETUDE-191-IX-K.md). B27, Bacher–de la Harpe–Nagnibeda (1997), DOI 10.24033/bsmf.2303 : définitions p. 170, propositions 1–4 et 8, lemmes 1–4 (§§4–6), passages des §7–9 ; propositions 5–6 réservées à IX.L. Réserve critique sur la preuve du lemme 3 p. 184, également dans la version des auteurs p. 14 : l’absence de sommets pendants n’exclut pas les ponts. B28, Shokrieh (2010), DOI 10.1515/jmc.2010.002, §2, lemmes 2.1–2.2, exemple 3.2, (3.1)–(3.4), th. 3.4, rem. 3.6, prop. 3.7, passages de l’annexe A. Baker–Norine (2007), résumé et présentation générale seulement ; Riemann–Roch différé. Références, liens, limites de lecture, hypothèses et Mathlib verrouillée dans l’étude ; aucune revendication de lecture intégrale ni compilation. Acquis 190 distincts des 77 résultats attendus.

## B27 — Consolidation formelle au lot 192

Mission020 : consolidation de la preuve historique du lemme 3 et de la proposition 4 de Bacher–de la Harpe–Nagnibeda. Le traitement des ponts ne repose pas sur la seule absence de sommets pendants. Voir le [registre 192](Documentation/ETUDES/ETUDE-192-INTEGRATION.md). Aucune nouvelle lecture bibliographique revendiquée.

## B27 — Consolidation formelle des discriminants au lot 193

Mission021 : réseaux duaux intrinsèques, groupes discriminants, accouplements finis et identifications critiques dans le périmètre de Bacher–de la Harpe–Nagnibeda étudié en 191. Voir le [registre 193](Documentation/ETUDES/ETUDE-193-INTEGRATION.md). Aucune nouvelle lecture bibliographique revendiquée.

## B28 — Consolidation formelle au lot 194

Mission022 : Jacobien intrinsèque, accouplement de monodromie de Shokrieh, expressions par inverses du laplacien, perfection, compatibilités discriminantes B27 et applications aux classes polaires. Intégration fondée sur les lectures consignées dans l’étude 191 et l’expertise P2. Aucune nouvelle lecture externe revendiquée. Riemann–Roch et applications cryptographiques hors périmètre.

## Lot documentaire 195 — IX.L, lectures ciblées

[Étude 195](Documentation/ETUDES/ETUDE-195-IX-L.md). Whitney (1933), *2-Isomorphic Graphs*, DOI 10.2307/2371127 : notice et revue historique, texte original non obtenu. B25 Oxley (2011), §§4.1–4.3, introduction §5.1, §5.3 pp. 145–150 (th. 5.3.1, lemmes et passages de preuve). B27, version acceptée des auteurs, propositions 5–6, §7 et lemme 5. Su–Wagner, arXiv:0908.4071, th. 1, cor. 2, lemme 13, cor. 15, passages §§2–4. Caporaso–Viviani, arXiv:0901.1389v3, §§2.3, 3.1–3.3, 4.1–4.2 (th. 3.1.1 et 4.1.10, ensembles C1, Delaunay, reconstruction des longueurs). Références, limites des lectures, ressources Mathlib verrouillée, preuves à établir et 60 objectifs approuvés dans l'étude. Pas de nouvelle numérotation B ni revendication de lecture intégrale. Acquis validés au lot 194 distincts des résultats attendus.

## Mission025 — Théorème général de Whitney

Intégration de D3–D8 dans le cadre des lectures ciblées de l’étude 195 : B25, Oxley, §5.3, théorème 5.3.1 et lemme 5.3.2, stratégie de décomposition et de recomposition exposée dans cette section. La formalisation utilise les structures natives de Mathlib et les acquis graphiques de Théorie. Aucune nouvelle lecture intégrale ni consultation du texte original de Whitney n’est revendiquée. Les échanges exploratoires avec Andrew Nelson ne donnent lieu à aucune contribution formelle établie ni dépendance externe.

## Mission026 — Géométrie de Voronoï des réseaux graphiques

B27, Bacher–de la Harpe–Nagnibeda (1997), [DOI 10.24033/bsmf.2303](https://doi.org/10.24033/bsmf.2303) : exploitation formelle des propositions 5 et 6 et du lemme 5 du §7, suivant les lectures ciblées de la version acceptée consignées dans [l’étude 195](Documentation/ETUDES/ETUDE-195-IX-L.md). Cellules intrinsèques, pertinence, circuits et cocircuits signés, transport isométrique et conséquences directes de Whitney. Les preuves formelles s’appuient sur les acquis de Théorie et Mathlib verrouillée. Aucune nouvelle lecture intégrale ni consultation indépendante de Conway–Sloane revendiquée. Les réciproques métriques et les résultats de Torelli restent différés.

## Mission027 — Géométrie de Delaunay et réciproques métriques

Exploitation formelle des lectures ciblées de Caporaso–Viviani (arXiv:0901.1389v3) et de Su–Wagner (arXiv:0908.4071) consignées dans [l’étude 195](Documentation/ETUDES/ETUDE-195-IX-L.md), en continuité avec B27 et les acquis relatifs à Whitney. Cellules de Delaunay, récupération des coordonnées et de leurs multiplicités, réciproques métriques graphiques et cographiques. Les preuves utilisent les acquis de Théorie et Mathlib verrouillée. Aucune nouvelle lecture intégrale ni formalisation générale des matroïdes réguliers n’est revendiquée.

## Après le lot 201 — Programme X

Le [programme X approuvé](Documentation/PROGRAMME-X.md) conserve les références de l'étude comparative et de son ajustement après T17, les pistes par orientation, les repères effectivement consultés lorsqu'identifiés et les limites de portée. Pour les ajouts X.F, X.G et X.L : Chaplick et al. (2022), DOI 10.1016/j.tcs.2022.03.031, §§3, 4.1, th. 1–2 ; Schramm (1993), DOI 10.1007/BF02761693, th. 1.3, 5.1, 8.1 et §10 ; Cannon–Floyd–Parry (1994), th. 3.0.1 ; Felsner (2013), §§4.2, 5, 5.1, th. 4.2 ; Prasolov–Skopenkov (2011), DOI 10.1016/j.jcta.2010.11.012, th. 4.3, lemme 5.4 et §6.1 ; Shirokovskikh (2025), DOI 10.1016/j.disc.2025.114419, résumé et introduction seulement. Les théorèmes d'extension de duaux, de pavage à combinatoire prescrite et de pavage de polygones orthogonaux ne résolvent pas en général la complétion parfaite simple. Les preuves, les hypothèses détaillées, les variantes et la comparaison avec Mathlib seront établies dans les études préparatoires. Pas de nouvelle numérotation B, ni revendication de nouvelle lecture intégrale.

## Lot documentaire 203 — X.A, théorie combinatoire et topologique des cartes

[Étude 203](Documentation/ETUDES/ETUDE-203-X-A.md). Tutte, *Combinatorial Oriented Maps* (1979), DOI 10.4153/CJM-1979-091-3, original, passages §§4–9 : 4.2–4.6, 6.1–6.5, 7.1–7.4, 8.1–8.7, 9.1 ; titre corrigé par rapport au programme exploratoire X. Gross–Tucker (1987), §§3.2.3–3.2.6, th. 3.2.3, passages §3.3 ; Mohar–Thomassen (2001), th. 3.2.4, preuve et cor. 3.2.5, pp. 90–91 ; Lazarus (2020), §§2.1.2–2.1.4, lemmes 2.6, 2.8–2.9, déf. 2.15, passages §2.2/th. 2.20 ; Dufourd (2008), DOI 10.4230/LIPIcs.STACS.2008.1349, résumé, présentation des hypercartes, déf. 2.3, th. 2.4, cor. 2.5 (preuve Coq complète non expertisée) ; Erickson (2023), notes *Planar Tree-Cotree*, passages ciblés. Liens, limites, comparaison avec le patrimoine 201 et Mathlib verrouillée dans l'étude. Pas de nouvelle numérotation B, ni revendication de lecture intégrale. 40 objectifs attendus approuvés ; réexamen obligatoire de X.A.4 avant formalisation.
