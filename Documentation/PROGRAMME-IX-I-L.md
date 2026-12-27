# Programme scientifique prévisionnel — orientations IX.I à IX.L

Accord direct de l'utilisateur, après reprise critique de l'état scientifique 169
(commit scientifique 99b5fdcba2a97176b92e68c3793951311443864e).
Les quatre orientations suivantes sont approuvées dans cet ordre. Les seize
étapes sont prévisionnelles : leur périmètre sera précisé par l'étude des
publications scientifiques originales, des acquis de Théorie et de Mathlib.

## IX.I — Théorie algébrique des coefficients de transfert et arithmétique des réseaux électriques

### IX.I.1 — Théorie des coefficients de transfert
Transpedances de Brooks–Smith–Stone–Tutte, formes bilinéaires associées aux laplaciens réduits, réciprocité de Maxwell, identités de composition, relations avec les résistances effectives et indépendance du sommet de référence.

### IX.I.2 — Transformations électriques
Identités de Sherman–Morrison et de Woodbury, complément de Schur, transformations des coefficients de transfert et des résistances effectives lors de l'adjonction, de la suppression et de la contraction d'arêtes.

### IX.I.3 — Arithmétique de la réduction électrique
Théorie de la réduction des courants entiers de Brooks–Smith–Stone–Tutte, relations entre PGCD, dimensions primitives, déterminants, cofacteurs et invariants des groupes critiques marqués.

### IX.I.4 — Arithmétique de la perfection
Théorèmes 6.12, 6.15 et 6.16 et corollaires 6.20 et 6.21 de Brooks–Smith–Stone–Tutte (1940), conditions de divisibilité, imperfections électriques et critères arithmétiques de perfection des rectangles et des carrés.

## IX.J — Théorie des réseaux pondérés et généralisation du théorème de la matrice-arbre

### IX.J.1 — Théorie des réseaux électriques pondérés
Matrices d'incidence et laplaciens pondérés, lois de Kirchhoff, principes de Dirichlet et de Thomson, conductances et résistances effectives pondérées.

### IX.J.2 — Théorie pondérée des arbres et des forêts
Théorème pondéré de la matrice-arbre de Kirchhoff, formule de Cauchy–Binet, polynômes générateurs multivariés des arbres couvrants et des forêts enracinées, relations avec les polynômes de bases des matroïdes graphiques.

### IX.J.3 — Théorème général de la matrice-arbre
Théorème de tous les mineurs de Chaiken, interprétation combinatoire des mineurs principaux et non principaux des laplaciens, correspondances entre ensembles de racines, permutations et sommes signées de forêts.

### IX.J.4 — Théorème des courants de transfert
Théorème de Burton–Pemantle, matrices de projection sur les espaces de coupures, identités déterminantales de dénombrement des arbres couvrants contenant des familles d'arêtes prescrites et généralisations pondérées.

## IX.K — Théorie des réseaux euclidiens entiers, des groupes discriminants et des Jacobiens des graphes

### IX.K.1 — Théorie métrique des réseaux entiers
Réseaux euclidiens entiers de cycles et de coupures de Bacher–de la Harpe–Nagnibeda, bases fondamentales, matrices de Gram, orthogonalité, déterminants et covolumes.

### IX.K.2 — Caractérisations métriques des graphes
Théorèmes de Bacher–de la Harpe–Nagnibeda relatifs à la bipartition, au caractère eulérien, à la maille, à la connexité par arêtes, à la non-séparabilité et à l'indécomposabilité orthogonale des réseaux entiers.

### IX.K.3 — Théorie des groupes discriminants
Réseaux duaux, groupes discriminants, formes bilinéaires finies, relations entre réseaux de cycles et de coupures, identification avec les groupes critiques et comportement sous dualité.

### IX.K.4 — Jacobien et accouplement de monodromie
Théorie des diviseurs et du Jacobien des graphes, accouplement de monodromie étudié par Shokrieh, symétrie, bilinéarité, non-dégénérescence, expressions par les inverses du laplacien et relations avec les classes polaires.

## IX.L — Théorie structurelle des matroïdes graphiques et théorèmes de reconstruction

### IX.L.1 — Isomorphismes et connexité des matroïdes
Théorie des isomorphismes de matroïdes graphiques, circuits et cocircuits, séparations, connexité matroïdale et relations avec les propriétés de connexité des graphes, suivant notamment Whitney et Oxley.

### IX.L.2 — Théorème de 2-isomorphie de Whitney
Identifications et scissions de sommets, torsions de Whitney, invariance des matroïdes graphiques, caractérisation des graphes 2-isomorphes et reconstruction des graphes 3-connexes à partir de leurs matroïdes.

### IX.L.3 — Géométrie des réseaux euclidiens graphiques
Polyèdres de Voronoï des réseaux entiers de cycles et de coupures, caractérisation des circuits et des coupures minimales, isométries de réseaux et reconstruction combinatoire suivant Bacher–de la Harpe–Nagnibeda.

### IX.L.4 — Théorèmes de Torelli pour les graphes
Tores jacobiens et d'Albanese métriques, théorème de Torelli de Caporaso–Viviani, équivalence cyclique, contraction des arêtes séparatrices et caractérisation des graphes par leurs structures métriques intrinsèques.

## Consignes scientifiques et méthodologiques

- Conserver la littérature scientifique comme fondement des développements, conformément à la mission initiale ;
- Vérifier les références, les attributions, les hypothèses et les démonstrations des résultats envisagés ;
- Éviter les développements mathématiques originaux prématurés et les redondances avec Théorie ou Mathlib ;
- Considérer T15 et T16 comme des objectifs scientifiques de long terme, sans réinterpréter T16 comme un objectif d'énumération informatique ;
- Considérer ce programme comme prévisionnel et soumettre à l'approbation de l'utilisateur toute modification substantielle de son contenu ou de son organisation ;
- Maintenir les règles méthodologiques existantes, notamment celles issues des lots 116 et 125.

L'approbation de ce programme ne constitue pas une autorisation de formaliser
immédiatement et sans réexamen l'ensemble des seize étapes. L'étude préparatoire
d'IX.I et ses objectifs précis doivent être soumis à approbation avant Lean.

Voir [étude bibliographique](ETUDES/ETUDE-170-BIBLIOGRAPHIE.md) et
[étude préparatoire IX.I](ETUDES/ETUDE-170-IX-I.md). Le dépôt GitHub est un
miroir public en lecture seule ; la référence opérationnelle demeure ~/Theorie.
Aucun changement méthodologique durable n'est autorisé par l'expérimentation.

## État après le bilan 183
IX.I.1–4 réalisées et validées (182c), clôture documentaire [183](BILANS/BILAN-183.md).
IX.J–IX.L inchangées et non engagées. Pause demandée ; reprendre par
l'étude préparatoire de IX.J et la soumission des objectifs précis.

## État après le bilan 185

IX.J.1 réalisée suivant les 58 objectifs de l'[étude 184](ETUDES/ETUDE-184-IX-J-1.md),
intégrée et certifiée localement au [bilan 185](BILANS/BILAN-185.md).
IX.J.2, IX.J.3, IX.J.4 et IX.K–IX.L : programme prévisionnel inchangé,
non engagés. Pas d'approbation automatique des étapes ultérieures. Le miroir
public reste à 183 jusqu'à la clôture d'IX.J. Attendre instructions.

## État après l'étude 186
Le lot 185 a été publié avec autorisation (commit b7b3a68) : ceci
actualise le constat historique du paragraphe précédent sur le miroir.
IX.J.1 est certifiée et clôturée. IX.J.2 : [étude 186](ETUDES/ETUDE-186-IX-J-2.md)
et programme détaillé de 45 objectifs approuvés ; formalisation et missions
non engagées. IX.J.3–4 et IX.K–IX.L non engagées, sans approbation automatique
des objectifs détaillés ultérieurs. Prochaine publication non engagée.

## État validé 187

IX.J.2 : 45/45 objectifs intégrés et certifiés techniquement ; [registre exhaustif](ETUDES/ETUDE-187-INTEGRATION.md), [bilan 187](BILANS/BILAN-187.md). P3 approuvée le 19 décembre 2026. IX.J.3–4 et IX.K–IX.L non engagées. Programme prévisionnel inchangé ; aucune approbation automatique des étapes suivantes.

## État après l'étude 188
Publication du lot 187 confirmée (commit 100f262b32ea715d87c05996f9a03ae610bcb1e2), IX.J.2 intégrée et certifiée. IX.J.3 et IX.J.4 : [étude conjointe 188](ETUDES/ETUDE-188-IX-J-3-4.md), 73 objectifs A–L approuvés (34+39), périmètre non dirigé et fini pondéré ; résultats attendus, aucune formalisation ni mission engagée. Les orientations IX.K–IX.L restent prévisionnelles et non engagées. Aucune publication supplémentaire ; attendre instructions.

## État validé 189

IX.J.3 : 34/34 objectifs intégrés et certifiés scientifiquement, 27 nouveaux modules, 323 déclarations explicites conservées. Voir le [registre exhaustif 189](ETUDES/ETUDE-189-INTEGRATION.md). P1, P2 et P3 acquis ; état scientifique validé 189.

IX.J.4 : 39 objectifs approuvés dans l’étude 188, mais aucune production ni intégration engagée au titre du lot 189. Son lancement requiert une instruction humaine distincte. IX.K–IX.L restent prévisionnelles et non engagées. Aucun changement du programme scientifique approuvé.

## État intégré et certifié 190 — P3 acquise

IX.J.4 : 39/39 objectifs approuvés dans l’étude 188 intégrés et certifiés scientifiquement au titre de Mission018. Les six familles G à L sont couvertes (5+8+5+7+8+6 objectifs). P1, P2 et P3 acquis ; P3 approuvée le 19 décembre 2026.

Les 182 déclarations expérimentales sont traitées : 172 déclarations intégrées dans 19 nouveaux modules (12 définitions et 160 théorèmes), dix déclarations remplacées par réutilisation. Certification consolidée : 401 modules, 4038 déclarations auditées, 6209 constantes distinctes ; aucun avertissement à examiner, aucune anomalie ni divergence.

Voir le [registre exhaustif 190](ETUDES/ETUDE-190-INTEGRATION.md) et le [bilan 190](BILANS/BILAN-190.md).

Le lot 190 constitue la référence scientifique approuvée en P3 ; le lot 189 complété par E7 demeure la dernière référence publiée. La publication du lot 190 a été explicitement autorisée le 19 décembre 2026 par une décision humaine distincte ; sa concordance distante doit être vérifiée.

IX.K–IX.L restent prévisionnelles et non engagées. Aucun changement du programme scientifique approuvé, aucune extension de périmètre et aucune approbation automatique des étapes suivantes.

## État après l’étude 191

IX.J.1–4 certifiées, lot 190 publié (commit b179921267bf44b52c18d302d68c23869b6e4271). IX.K : [étude 191](ETUDES/ETUDE-191-IX-K.md), 77 objectifs A–M approuvés : 18 IX.K.1, 18 IX.K.2, 17 IX.K.3, 17 IX.K.4 et 7 certificats. Acquis 190 distincts des résultats attendus ; aucune formalisation ni mission engagée. Les extensions pondérées générales, Riemann–Roch, groupes de Witt et applications cryptographiques restent différés ; IX.L prévisionnelle et non engagée. Aucun accès distant en écriture ; attendre instructions.

## Mission019 — intégration 191

Actualisation limitée à IX.K.1.

Mission019A, Mission019BC et Mission019M :
21 objectifs expertisés favorablement en P2,
sans réserve scientifique résiduelle.

Les 272 déclarations expérimentales sont réparties
en 184 A, 35 B, 5 C et 48 D, sans catégorie E.

L'intégration conserve 267 déclarations dans six
modules officiels compilés.

Au stade préparatoire, la certification consolidée et P3 restaient à obtenir.
À ce stade préparatoire, IX.K.1 ne pouvait pas encore être présentée comme
nouvelle référence scientifique approuvée.

Aucun nouvel engagement de IX.K.2, IX.K.3, IX.K.4
ou IX.L ne résulte de cette intégration.

Voir [le registre 191](ETUDES/ETUDE-191-INTEGRATION.md).


## Approbation P3 — Mission019 — lot 191

État courant au 22 décembre 2026 :

IX.K.1 intégrée, certifiée et approuvée en P3.

407 modules ; 4038 déclarations de la sélection
historique auditée ; 6595 constantes distinctes
inspectées.

Mission019 : 267 déclarations intégrées,
386 constantes inspectées, aucune anomalie
ni divergence.

Lot 191 : référence scientifique approuvée.

Phase 6.1 autorisée ; publication non autorisée à la date de P3.

Cette actualisation prévaut sur les mentions
préparatoires antérieures relatives au lot 191.


IX.K.1 : 21 objectifs couverts par Mission019,
dont les certificats métriques associés.
IX.K.2, IX.K.3, IX.K.4 et IX.L non engagées.
Le programme scientifique approuvé reste inchangé.
Dernière référence publiée avant Mission019 : lot 190.

## Autorisation de publication — Mission019 — lot 191

Autorisation acquise le 22 décembre 2026.

Lot 191 : référence scientifique approuvée et
autorisée à la publication sur origin/main.

Phase 6.1 approuvée ; phase 6.2 acquise ;
phase 6.3 autorisée.

À la date de cette autorisation, la publication effective restait à confirmer.
Les mentions préparatoires antérieures sont historiques.

## Publication effective — Mission019 — lot 191

Publication scientifique confirmée le 22 décembre 2026
à 01:14:41 UTC sur origin/main.

Commit scientifique officiel :
a862093be81d9f6ce37945c8e2ae92c601bada0c.

Concordance locale et distante vérifiée.
Le lot 191 devient la référence scientifique publiée.
Le lot 190 est conservé comme référence historique.

P1, P2 et P3 acquises.
21 objectifs validés, 267 déclarations intégrées,
407 modules et 6595 constantes distinctes inspectées.
Les 272 déclarations expérimentales sont préservées.

Aucune modification des sources certifiées.
Aucun engagement de IX.K.2–IX.K.4 ni de IX.L.

Les mentions antérieures de publication en attente
décrivent les étapes précédant le push officiel.

## Mission021 — intégration et certification du lot 193

IX.K.3 : 17 objectifs G–I et certificat M6 intégrés et certifiés, soit 18/18 objectifs. Six modules, 163 déclarations intégrées couvertes. Voir le [registre 193](ETUDES/ETUDE-193-INTEGRATION.md) et le [bilan 193](BILANS/BILAN-193.md).

P3 approuvée et publication du lot 193 explicitement autorisée le 22 décembre 2026. Le lot 193 constitue la nouvelle référence scientifique approuvée. IX.K.4 et IX.L non engagées. Programme scientifique approuvé inchangé.

## Mission022 — intégration du futur lot 194

IX.K.4 : 17 objectifs J–L et certificat M7 intégrés et compilés, soit 18/18 objectifs. Sept nouveaux modules, quatre modules historiques adaptés, 158/158 correspondances expérimentales justifiées et 156 nouvelles déclarations distinctes, dont 139 publiques et 17 privées.

Couverture du programme IX.K : Mission019, 21 objectifs ; Mission020, 20 ; Mission021, 18 ; Mission022, 18. Total : 77/77 objectifs intégrés. Certification consolidée officielle réussie ; P3 approuvée et publication du lot 194 explicitement autorisée le 22 décembre 2026. IX.L non engagée. Programme scientifique approuvé inchangé.

## Clôture d'IX.K et étude 195 d'IX.L

Lot 194 publié (df36a151dd90be672b4a93b1fef633fd56cfae7d), IX.K clôturée : 77/77 objectifs. IX.L : [étude 195](ETUDES/ETUDE-195-IX-L.md), 60 objectifs scientifiques A–I approuvés le 23 décembre 2026 (13 IX.L.1 ; 14 IX.L.2 ; 14 IX.L.3 ; 14 IX.L.4 ; 5 certificats). Maintien de l'ordre des quatre étapes ; conséquences graphiques et cographiques du résultat de Su–Wagner retenues sans formalisation générale des matroïdes réguliers. Les objectifs sont attendus, non certifiés. Aucun lancement de mission ni de production Lean ; attendre instructions. La référence scientifique demeure 194.

## Mission023 — Intégration du futur lot 195

IX.L.1 : A1–A6 et B1–B7 ; certificat I1. Les 14 objectifs sont intégrés et compilés. Sept modules dans la nouvelle bibliothèque Matroides et un certificat dans Certification. Compléments génériques, correspondances graphiques, connexité, séparations et non-unicité graphique. Programme scientifique approuvé inchangé. Certification officielle consolidée réussie ; P3 approuvée ; publication autorisée le 23 décembre 2026. Aucun engagement des missions suivantes.

## Mission024 — Intégration partielle d’IX.L.2 et certificat I2

Lot 196 en préparation, 23 décembre 2026. C1–C6, D1–D2 et I2 : 9/9 objectifs intégrés et compilés. Couverture cumulée d’IX.L : 23/60, dont 13/13 pour IX.L.1, 8/14 pour IX.L.2 et 2/5 certificats. Sens direct de la 2-isomorphie de Whitney, caractérisation des cocircuits non séparants et reconstruction d’incidence sous les hypothèses établies. D3–D8, IX.L.3–4 et les autres certificats restent différés. Certification officielle réussie le 23 décembre 2026 ; P3 approuvée et publication autorisée le 23 décembre 2026. Aucun lancement de mission suivante ni autorisation de publication implicite.

## Mission025 — Achèvement de l’intégration d’IX.L.2

25 décembre 2026. D3–D8 : six objectifs intégrés et certifiés. Théorème général de 2-isomorphie de Whitney et spécialisation unilatérale aux réseaux 3-connexes dans leurs périmètres respectifs. Couverture locale cumulée : 29/60, dont 13/13 pour IX.L.1, 14/14 pour IX.L.2 et 2/5 certificats. Certification officielle réussie le 25 décembre 2026 ; approbation P3 obtenue le 25 décembre 2026. Programme scientifique approuvé inchangé. IX.L.3–4 et les trois autres certificats restent différés. Aucune mission suivante engagée. Publication du lot 197 explicitement autorisée le 25 décembre 2026.

## Mission026 — Intégration partielle d’IX.L.3 et certificat I3

26 décembre 2026. E1–E7, F1–F2 et I3 : dix objectifs intégrés et certifiés. Quatre nouveaux modules et deux modules historiques enrichis ; 194/194 correspondances nominatives uniques. Couverture locale cumulée : 39/60, dont 13/13 IX.L.1, 14/14 IX.L.2, 9/14 IX.L.3, 0/14 IX.L.4 et 3/5 certificats. Certification officielle favorable ; P3 approuvée le 26 décembre 2026. F3–F7, IX.L.4 et I4–I5 différés. Programme approuvé inchangé ; aucune mission suivante engagée ; publication du lot 198 explicitement autorisée.

## Mission027 — Achèvement de l’intégration d’IX.L.3

26 décembre 2026. F3–F7 : cinq objectifs intégrés et certifiés. Huit nouveaux modules, aucune modification des sources historiques ; 240/240 déclarations expérimentales couvertes, dont deux substitutions patrimoniales, et une nouvelle mutualisation. Couverture locale cumulée : 44/60, dont 13/13 IX.L.1, 14/14 IX.L.2, 14/14 IX.L.3, 0/14 IX.L.4 et 3/5 certificats. Certification officielle favorable : 466 modules, 8699 jobs Lake, 9166 constantes distinctes inspectées, conservation des 8825 constantes historiques. IX.L.3 intégralement certifiée. Programme scientifique approuvé inchangé ; IX.L.4 et I4–I5 restent différés. P3 approuvée le 26 décembre 2026 ; publication demandée, push soumis à autorisation distincte. Aucune mission suivante engagée.

## Mission028 — Intégration de la première partie d’IX.L.4 et certificat I4

26 décembre 2026. G1–G7 et I4 : huit objectifs intégrés et certifiés. Huit nouveaux modules et un enrichissement additif historique ; 211/211 déclarations expérimentales couvertes. Couverture locale certifiée : 52/60 (86,67 %), dont 13/13 IX.L.1, 14/14 IX.L.2, 14/14 IX.L.3, 7/14 IX.L.4 et 4/5 certificats. Certification officielle favorable : 474 modules, 8771 jobs Lake, 9481 constantes distinctes, conservation intégrale des 9166 constantes historiques. H1–H7 et I5 restent différés. Programme scientifique inchangé. P3 approuvée et publication autorisée le 26 décembre 2026 ; push soumis à autorisation distincte.

## Mission029 — Achèvement de l’intégration d’IX.L.4 et certificat I5

27 décembre 2026. H1–H7 et I5 : huit objectifs intégrés et compilés. Dix nouveaux modules et quatre modules historiques enrichis. Correspondance exhaustive : 208/208 déclarations expérimentales, dont sept substitutions historiques vérifiées. Couverture scientifique intégrée : 60/60, dont 13/13 IX.L.1, 14/14 IX.L.2, 14/14 IX.L.3, 14/14 IX.L.4 et 5/5 certificats. Certification officielle consolidée favorable : 484 modules, 8791 jobs Lake, 9782 constantes distinctes inspectées, 311 ajouts, dix auxiliaires de preuve générés supprimés et huit corps historiques mutualisés sans modification de signature, type ou axiomes. Aucun avertissement à examiner, axiome non usuel, anomalie ou divergence. IX.L intégralement certifiée (60/60) ; P3 approuvée le 27 décembre 2026. Programme approuvé inchangé ; T15 et T16 demeurent des objectifs de long terme. Publication autorisée le 27 décembre 2026 ; push soumis à autorisation distincte.
