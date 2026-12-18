# Reprise bibliographique après IX.H — conservation documentaire 170

État étudié : clôture 169, miroir GitHub au commit 99b5fdcba2a97176b92e68c3793951311443864e.
Mission : formalisation des théories pertinentes pour les rectangles pavables
par des carrés deux à deux différents. T15 et T16 à long terme ; ne pas
réduire T16 à une énumération, ni soumettre toute étape intermédiaire à ces deux objectifs.
La première proposition (normalisation/canonisation et symétries) n'a pas été
approuvée : pertinence scientifique prioritaire non établie.
Ce document conserve la substance de l'étude comparative précédente, avec
les passages effectivement consultés et les limites de lecture ; il ne prétend
pas reproduire intégralement le texte conversationnel ni les articles.

## 1. Références, résultats et portée des lectures

- **B02** — R. L. Brooks, C. A. B. Smith, A. H. Stone, W. T. Tutte,
  *The dissection of rectangles into squares*, Duke Math. J. 7 (1940),
  312–340. [Fac-similé](https://carlo-hamalainen.net/stuff/Brooks%2C%20Smith%2C%20Stone%2C%20Tutte%20-%20The%20dissection%20of%20rectangles%20into%20squares%20%281940%29.pdf).
  Lecture ciblée des §§2, 4, 5, 6, notamment 2.2–2.3, 4.2, 5.22,
  6.12–6.21 (images pp. 325–327 pour les formules détériorées par OCR).
  Transpedances entières symétriques, composition et transformations ; normalisation
  géométrique ; réduction par PGCD des courants, divisibilité et perfection.
  Lacune directe après IX.H : les résistances et côtés sont connus, pas tous
  les coefficients croisés ni la théorie des imperfections arithmétiques.
  Réserves sur le domaine du corollaire 6.21 ; voir étude IX.I.
- **B12** — S. Chaiken, *A combinatorial proof of the all minors matrix tree theorem*,
  SIAM J. Alg. Disc. Meth. 3 (1982), 319–329, [DOI](https://doi.org/10.1137/0603033).
  Résumé consulté ; texte intégral de Chaiken non vérifié. Tous les mineurs,
  forêts avec correspondance entre racines et signes de permutations ; extension
  du théorème de Kirchhoff. À lire intégralement avant la formalisation.
- **B11** — S. Caracciolo, J. L. Jacobsen, H. Saleur, A. D. Sokal, A. Sportiello,
  *Fermionic field theory for trees and forests* (2004),
  [texte](https://arxiv.org/pdf/cond-mat/0403271), introduction, équations (1)–(3).
  Formules pondérées des arbres et forêts, mineurs ; pas de lecture exhaustive
  des signes ni de la théorie de Grassmann, qui n'est pas proposée.
- R. Burton et R. Pemantle, *Local characteristics, entropy and limit
  theorems for spanning trees and domino tilings via transfer-impedances*,
  Ann. Probab. 21 (1993), 1329–1371,
  [PDF](https://math.bme.hu/~balint/oktatas/perkolacio/percolation_papers/burton_pemantle.pdf).
  Théorème 4.2 ciblé : contexte des graphes périodiques ; ne pas confondre
  avec un énoncé fini sans reprendre les hypothèses. Lecture complémentaire :
  Y. Wigderson, [Uniform spanning trees](https://n.ethz.ch/~ywigderson/math/teaching/UniformSpanningTrees.pdf),
  §4, déterminant des courants de transfert pour l'arbre uniforme fini.
  R. Lyons et Y. Peres, [Probability on Trees and Networks](https://rdlyons.pages.iu.edu/prbtree/),
  site consulté, PDF complet inaccessible lors de l'étude.
  L'intérêt est l'identité déterminantale et les forêts prescrites, non la
  simulation ni un programme probabiliste indépendant.
- **B27** — R. Bacher, P. de la Harpe, T. Nagnibeda,
  *The lattice of integral flows and the lattice of integral cuts on a finite graph*,
  Bull. Soc. Math. France 125 (1997), 167–198,
  [PDF](https://numdam.org/item/10.24033/bsmf.2303.pdf).
  Propositions 1, 2, 4, 5, 6 et définitions discriminantes ciblées.
  Déterminant égal au nombre d'arbres, parité liée aux graphes bipartis/eulériens,
  minima quadratiques liés à la maille et à la connexité par arêtes,
  décomposition orthogonale liée à la non-séparabilité, cellules de Voronoï
  décrites par circuits et coupures, isométries et structure cyclique.
  Distinguer lattice nul, minimum sur vecteurs non nuls, ponts, boucles,
  sommets isolés et conventions de non-séparabilité. Prolonge IX.E/IX.G :
  réseaux entiers déjà présents mais structure métrique et discriminante incomplètes.
- **B28** — F. Shokrieh, *The monodromy pairing and discrete logarithm on
  the Jacobian of finite graphs*, J. Math. Cryptol. 4 (2010), 43–57,
  [prépublication](https://arxiv.org/pdf/0907.4764), §§2–3, th. 3.4,
  prop. 3.7 et début de l'annexe. Jacobien fini, pairing à valeurs Q/Z,
  symétrie, bilinéarité, non-dégénérescence, inverse généralisé du Laplacien.
  Sur diviseur polaire, auto-accouplement = résistance modulo Z sous
  conventions compatibles. Hypothèses (graphe fini connexe sans boucle)
  à adapter explicitement. Ne pas engager la cryptographie ni le logarithme discret.
- M. Baker et S. Norine, *Riemann–Roch and Abel–Jacobi theory on a finite graph*,
  Adv. Math. 215 (2007), 766–788,
  [PDF](https://www.pdmi.ras.ru/~lowdimma/sandpile/baker-norine.pdf),
  [prépublication](https://arxiv.org/abs/math/0608360). Introduction,
  th. 1.8 et 1.12 : Riemann–Roch pour le rang des diviseurs,
  r(D)-r(K-D)=deg(D)+1-g ; Abel–Jacobi supérieur et connexité par arêtes.
  Les hypothèses exactes et preuves n'ont pas fait l'objet d'une étude
  complète. Forte valeur intrinsèque mais rapport à la perfection non encore
  suffisamment établi ; théorie complète différée.
- **B25** — J. Oxley, *Matroid Theory*, 2e éd., Oxford (2011),
  [PDF](https://www.math.ens.psl.eu/~benoist/refs/Oxley.pdf), §5.3,
  pp. 145–147, th. 5.3.1 et lemme 5.3.2. Isomorphie des matroïdes
  graphiques, opérations de Whitney, reconstruction en 3-connexité.
  Attention aux sommets isolés, boucles, conventions de 3-connexité.
  Le rang et Tutte sont déjà développés ; la structure d'isomorphie ne
  se réduit pas à l'égalité du polynôme. Lecture originale de Whitney à faire.
- L. Caporaso et F. Viviani, *Torelli theorem for graphs and tropical curves*,
  Duke Math. J. 153 (2010), 129–171,
  [prépublication](https://arxiv.org/pdf/0901.1389), introduction,
  th. 3.1.1 et cor. 3.1.2 : équivalence cyclique après contraction des
  arêtes séparatrices caractérisée par le tore d'Albanese (avec métrique),
  reconstruction sous hypothèses de connexité. Ne pas confondre avec
  l'isomorphisme abstrait des groupes critiques finis. Preuve générale à étudier.
- E. B. Curtis, D. Ingerman et J. A. Morrow, *Circular planar graphs and
  resistor networks*, Linear Algebra Appl. 283 (1998), 115–150,
  [PDF](https://sites.math.washington.edu/~curtis/cim.pdf),
  définitions, th. 1–4 et passage 4.2. Matrice de réponse de bord,
  complément de Schur, opérations Y–Delta et réseaux critiques,
  mineurs circulaires et récupération des conductances sous hypothèses.
  Deux pôles ne suffisent pas à reconstruire un réseau ; extension
  multiport et pondérée intéressante, mais programmation autonome différée.
- W. T. Tutte, *How to draw a graph*, Proc. London Math. Soc. 13 (1963),
  743–767, [PDF](https://www.cs.jhu.edu/~misha/Fall07/Papers/Tutte63.pdf),
  introduction, §2 et §§9.2–9.3. Plongements barycentriques avec face
  extérieure convexe et hypothèses de connexité ; ne pas généraliser à
  toute carte avec boucles, parallèles ou séparateurs. Utile à la théorie
  des dessins plans, mais pas un préalable immédiat à IX.I.
- É. Fusy, D. Poulalhon et G. Schaeffer, *Bijective counting of plane
  bipolar orientations and Schnyder woods*, [PDF](https://monge.univ-eiffel.fr/~fusy/Articles/FuPoSc09.pdf),
  th. 1, prop. 3, §2. Bijections combinatoires entre orientations
  bipolaires, décompositions séparantes de quadrangulations et triples de
  chemins non intersectants. La théorie structurelle est pertinente ;
  pas de priorité d'énumération numérique ni de réinterprétation de T16.
- **B08** — N. Biggs, *Rectangulations* (1969),
  [PDF](https://img1.wsimg.com/blobby/go/7f7ecfb1-a576-4549-a811-5c6d704c80c5/downloads/M1969a.pdf?ver=1596551603550),
  introduction et th. III–IV, en regard de B02 §§4.2–4.3.
  Normalisation du réseau et des rectangulations, dégénérescences, données
  topologiques. Motivation scientifique réelle pour la normalisation,
  sans justifier un tri canonique arbitraire ou un programme de symétries.
- S. Felsner, A. Nathenson et C. D. Tóth, *Aspect ratio universal
  rectangulations*, [prépublication](https://arxiv.org/pdf/2112.03242),
  §1.2, th. 2–3, lemme 9. Universalité faible et forte des rapports
  d'aspect (classes appropriées de rectangulations génériques sans
  croisement quadruple) : découpe récursive pour la première, découpe
  one-sided pour la seconde. Notions d'équivalence distinctes ; ne garantit
  ni carrés ni perfection. Piste de géométrie des rectangulations différée.
- C. A. B. Smith et W. T. Tutte, *A class of self-dual maps* (1950),
  [DOI](https://doi.org/10.4153/CJM-1950-017-8), introduction et th. IV, IX.
  Cartes autoduales à réflexions particulières, transpedances nulles pour
  certaines paires, conséquences pour des carrés pavés à symétrie diagonale.
  Ne donne pas la perfection générale ; autodualité combinatoire distincte
  d'une symétrie géométrique. Piste à conserver sans priorité autonome.

Autres références déjà enregistrées : B26 Reiner (matroïdes orientés), B29 McKay
et B30 Brinkmann–McKay (génération), non relues dans cette étude ; B07 Kenyon
non relue ici. Freiling–Rinne et autres pistes repérées ne constituent pas
des lectures nouvelles vérifiées. Voir BIBLIOGRAPHIE.md pour l'historique.
Pas de renumérotation prématurée des références nouvelles.

## 2. Appréciation comparative et décision

1. Coefficients croisés, transformations, réduction et perfection : priorité
   maximale car les résultats de B02 sont mathématiquement proches du cœur de
   la mission et exploitent les acquis (Ohm/Kirchhoff, matrices réduites,
   déterminants, forêts, groupes critiques marqués, reconstruction).
2. Pondération, tous mineurs, courants de transfert : généralisation
   substantielle de fondements existants, cohérence avec IX.I ; exige signes,
   produits de poids, graphes à arêtes indexées et conventions sur les forêts.
3. Réseaux euclidiens, discriminants et monodromie : approfondissement
   de IX.E/G avec résultats structurels majeurs, pas une simple réécriture.
4. Isomorphismes, Whitney, Voronoï et Torelli : répond à des questions
   de reconstruction objectives sans imposer de représentants canoniques.
   Dépend de la théorie structurelle et métrique des étapes précédentes.

Les pistes normalisation, équivalence de rectangulations, réseaux circulaires
planaires inverses, plongements barycentriques, orientations bipolaires,
Riemann–Roch et autodualité demeurent ouvertes, non écartées définitivement.
Leurs dépendances et la pertinence pour le pavage parfait demandent davantage
de lecture ; aucune ne justifie seule une réorientation immédiate.
Le programme IX.I–L a été approuvé dans cet ordre par l'utilisateur,
avec réexamen préalable et approbation des modifications substantielles.
Les résultats non lus intégralement restent des pistes et non des théorèmes
prêts à formaliser. Voir PROGRAMME-IX-I-L.md.
