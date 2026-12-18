# Bilan 183 — IX.I : transferts et arithmétique des réseaux électriques

## Périmètre, autorité et validation
Programme IX.I–IX.L approuvé au lot documentaire 170 et objectifs précis
d'IX.I approuvés avant 171. [Étude préparatoire](../ETUDES/ETUDE-170-IX-I.md),
[étude bibliographique](../ETUDES/ETUDE-170-BIBLIOGRAPHIE.md),
[programme](../PROGRAMME-IX-I-L.md). Bibliothèque et conventions électriques
unitaires conservées. Aucune modification du programme, des versions ou
de la méthodologie. GitHub reste le miroir en lecture seule ; base scientifique
publique 169 au commit 99b5fdcba2a97176b92e68c3793951311443864e.

| État | Modules Lean | Déclarations de la sélection historique |
| --- | ---: | ---: |
| 169 | 288 | 2981 |
| 182c | 311 | 3161 |
| Gain IX.I | 23 | 180 |

311 modules : Fondations 13, Graphes 43, Reseaux 84 (dont GroupesCritiques),
Pavages 37, Interfaces 54, Constructions 19, Exemples 47, Certification 14.
Les 180 noms supplémentaires ne sont pas 180 théorèmes indépendants :
ils incluent des définitions et auxiliaires. Toutes les cibles ont été
validées, sans avertissement résiduel, avec les axiomes usuels.
Retour utilisateur 182c : build global 3173 jobs, LAKE_BUILD=OK (3 s),
AUDIT=OK (3161 déclarations). Journal local conservé
`temp/theorie-182c-audit-global.9DHAhGAM.log`.
Le contrôle consolidé existant (134b/161), complément du contrôle historique,
a également réussi : temp/controle134-966pgnbx/rapport.json ; 5031 constantes distinctes, 5056 occurrences, 660 imports, 30 redondances ; origines multiples 16, externes 1, différences de corps 1. Sources SHA-256 `6c1d0c656a113502a1c025e919ca838a8e86a16b19940069ee2bed4f76ea8886`.
Le contrôle inclut tests témoins, inspection, inventaire et comparaison
des axiomes ; aucune anomalie, divergence ou avertissement projet.
Les observations de provenance de l'inspection ne sont pas assimilées
à des anomalies. Clôture documentaire sans modification de source Lean.

## Actualisation du verrou technique (183a)
Le premier contrôle consolidé 183 a échoué avant toute installation
documentaire : empreinte technique différente du verrou 161. Diagnostic
local communiqué : les cinq fichiers techniques correspondent exactement
aux octets du commit public 169. L'ancienne empreinte de .gitignore,
90f143d3897883c6a2246a1ebfe96325387da581723308b6f5ba6d9c47b516f5,
a été retrouvée dans Archives/EMPREINTES-Theorie-2026-12-14.sha256.
Sa substitution dans le calcul d'empreinte, les quatre autres fichiers
inchangés, reconstitue exactement l'empreinte 161/168a :
5d58da1616014556dfdd14c5ef7ffd89e3f71e63a34c7ffd41fb6982848f3469.
L'empreinte technique publiée est :
68cb4f41f2bcf29e95977acc2f7b7a3f175569f30983a29145039880cb0d7cde.
La nouvelle empreinte SHA-256 de .gitignore est
bce319aefbd9b81b8d314ba1e343209905f7059abf8e262a43ee29fcedca7973.
L'utilisateur a explicitement approuvé l'actualisation du verrou.
Seule cette constante de Outils/theorie.py est remplacée (pilote SHA-256
f5071b2b6d723d4f6df6fcfe68d878645bebe68c6a84432a3ada19ce68df7a08
devient 5aca97dc1b1db500f3816bacbf80f4020749ec2da359008b3332cdf5496513e6).
Aucun fichier Lean, .gitignore, Verifier.sh, manifeste, toolchain,
configuration Lake, autre outil ni règle de contrôle n'est modifié.
Ancien rapport 168a conservé comme référence historique de son périmètre,
nouveau rapport promu après contrôle complet. Ne pas réinterpréter un
rapport antérieur en fonction du nouveau verrou.

## IX.I.1 — Coefficients croisés et formes bilinéaires
Pour un réseau fini connexe unitaire, s_ab désigne la source delta_a−delta_b
restreinte hors du sol g, L_g le laplacien réduit et τ le nombre d'arbres.
Z(ab,cd)=s_cdᵀ L_g⁻¹ s_ab ; A(ab,cd)=s_cdᵀ adj(L_g) s_ab=τ Z(ab,cd).
Coefficients rationnels et réels compatibles, transpedances entières,
indépendance du sol, réciprocité de Maxwell, composition, antisymétrie,
nullité pour couples dégénérés, polarisation par quatre diagonales.
Z(ab,ab)=R_eff(a,b), A(ab,ab)=F_ab pour a≠b, nombre de forêts à deux racines ;
les couples dégénérés ont transfert nul. Forme bilinéaire symétrique,
positive sur les sources équilibrées, sans affirmer une non-dégénérescence
sur le type redondant des couples. Courants d'arêtes signés = différence
de potentiel ; distinction entre coefficient entre paires et courant.
Modules TransferCoefficients, TransferForms ; [171](../ETUDES/ETUDE-171.md),
[172](../ETUDES/ETUDE-172.md).

## IX.I.2 — Transformations
Identités de Woodbury pour A+UV, Sherman–Morrison et déterminant-rang-un
sur les corps avec les hypothèses d'inversibilité nécessaires ; réutilisation
des ressources Mathlib du complément de Schur, sans reconstruire ce dernier.
Pour x paire distinguée et L'=L+λs_x s_xᵀ :
Z'(p,q)=Z(p,q)−λZ(p,x)Z(x,q)/(1+λZ(x,x)).
Adjonction et suppression, y compris identité entière de comptage pour
suppression déconnectante, mais pas de formule d'inverse singulière.
Pour contraction d'une arête non boucle, ou identification de deux sommets
distincts : Z_C(p,q)=Z(p,q)−Z(p,x)Z(x,q)/Z(x,x), avec transport des couples ;
τ_C=τZ(x,x). Identités entières après multiplication par les nombres d'arbres,
divisibilité des mineurs de transpedances d'ordre deux par τ.
La preuve de contraction passe par la correction des potentiels et Kirchhoff
sur le quotient. Le pont annulant le dénominateur de suppression et la
boucle de transfert nul sont traités sans division illicite.
Modules RankOneUpdates, ElectricalRankOne, TransferContraction,
IntegerTransferMinors ; [172](../ETUDES/ETUDE-172.md),
[173](../ETUDES/ETUDE-173.md), [174](../ETUDES/ETUDE-174.md).

## IX.I.3 — Réduction intrinsèque et groupes critiques
J_e=A(ab,e), m=PGCD des |J_e|, H=τ, V=F_ab (convention B02,
non celle des dimensions géométriques). Sous pôles distincts et connexité :
m>0, m divise H et V, normalisation primitive unique. Le plus petit entier
positif annulant les dénominateurs du potentiel de courant unité vaut H/m ;
il est l'ordre de la classe polaire dans le groupe critique, dont l'indice
est m. Si w=H/m, h=V/m, k=PGCD(H,V), d=PGCD(w,h), alors k=m d.
Les interfaces anciennes de IX.E sont réutilisées : réseau de niveaux
et toute présentation compatible avec un pavage primitif. Cela n'affirme
pas qu'une présentation arbitraire soit compatible ni irréductible.
Modules CurrentReduction, CurrentReductionCritical, PrimitiveCurrentReduction,
ReductionNormalization et PrimitiveReductionCompatible ;
[174](../ETUDES/ETUDE-174.md), [175](../ETUDES/ETUDE-175.md),
[182](../ETUDES/ETUDE-182.md).

## IX.I.4 — Arithmétique de la perfection
- B02 (6.12) : k divise m², formulation par divisibilité équivalente à
  l'énoncé de la racine carrée supérieure ; (6.13) d divise m ; (6.14)
  dans le carré primitif, le côté commun divise m ; (6.15) m=1 ssi k=1.
  Interfaces aux dimensions primitives. Complexité première implique
  irréductibilité, pas encore perfection. [176](../ETUDES/ETUDE-176.md).
- B02 (6.11) qualifié : courant complet nul d'une arête non boucle dont
  la suppression conserve la connexité implique m>1. Pas d'extension
  inconditionnelle au pont ou à la boucle. (6.17) : argument des facteurs
  premiers pour les PGCD de la progression H+nV.
  [177](../ETUDES/ETUDE-177.md).
- B02 (6.16–6.19) : invariant des courants complets sous adjonction
  polaire répétée, bornes strictes des différences de transfert via les
  coupures de seuil, exclusion des cas d'égalité, inégalité de PGCD puis
  argument arithmétique (6.17). Deux indices actifs distincts, mêmes
  magnitudes, non parallèles dans les deux orientations et absence de
  la coupure de deux arêtes laissant les pôles du même côté impliquent
  m>1, avec hypothèses du réseau connexe sans boucle. Invariance signée
  par réorientation. [178](../ETUDES/ETUDE-178.md),
  [179](../ETUDES/ETUDE-179.md), [180](../ETUDES/ETUDE-180.md).
- B02 (6.20) : avec ces exclusions structurelles, irréductibilité implique
  injectivité des modules des courants non nuls. (6.21) qualifié :
  complexité première et mêmes exclusions impliquent cette injectivité.
  Passage à la perfection des pièces actives par les théorèmes de
  reconstruction à deux réseaux orthogonaux et par l'interface compatible
  (pavage déjà donné et magnitudes injectives). Les hypothèses de
  connexité, pôles distincts, flux et positivité des pièces ne disparaissent
  pas. Aucune réciproque à (6.16), ni classification. [181](../ETUDES/ETUDE-181.md).

Le triangle de complexité 3 est un contre-exemple certifié à une lecture
sans restriction structurelle de (6.21) : après suppression polaire,
le chemin de deux arêtes a τ=1, F=2, m=1, J=(1,1) et une coupure triviale.
La qualification ne tranche pas définitivement la classe de c-nets
implicitement visée par les auteurs. L'exemple 32×33, parfait mais
réductible (m=2), rappelle qu'irréductibilité n'est pas nécessaire.
Les sept certificats de TransferRegression testent exactement en plus
les deux parallèles opposées et la boucle (J=(1,−1,0), transfert 1/2,
transpedance inchangée pour le second sol), la suppression de boucle
(τ=2), le transfert nul après identification des pôles, les ponts
(τ après suppression=0) et les deux courants du chemin égaux à 1.
Ils s'appuient sur les comptages élémentaires antérieurs, pas sur une
simulation ou une énumération de pavages. [182](../ETUDES/ETUDE-182.md).

## Appréciation scientifique et limites
Les quatre étapes approuvées sont couvertes dans leur périmètre et avec
les qualifications documentées. Le lien entre l'arithmétique des courants,
les groupes critiques marqués et les critères de perfection est l'apport
central. La positivité des transferts diagonaux et les formules de mineurs
prépareront IX.J ; les invariants de réduction prépareront IX.K.
Les réseaux restent unitaires ; pas de théorie des conductances variables,
de théorème de tous les mineurs, de courant de transfert déterminantal
(Burton–Pemantle), de formes discriminantes ou de reconstruction matroïdale.
Pas de suffisance structurelle générale par 3-connexité ici ; pas de nouvelle
canonisation ni de classification. Les exemples de IX.H fournissent les
valeurs antérieures pour 32×33 et 112×112, mais ne constituent pas une
nouvelle certification exhaustive des transferts de ces pavages.
T15 et T16 restent des objectifs scientifiques de long terme, T16 non
réinterprété en énumération informatique.
Sources : B02 (1940), passages précisés dans les études ; Henderson–Searle
(1981) §§2–4 pour Woodbury et rang un ; originaux Sherman–Morrison et
Woodbury (1950) non obtenus intégralement, notices seulement. Conserver
les réserves et lectures de l'étude 170 et des études 171–182, sans attribuer
aux documents non lus une consultation effective.

## Retour méthodologique de l'expérimentation GitHub
Acquisition ciblée au commit 169, versions et signatures vérifiées par
lecture seule, réutilisation des sources locales générées dans la
conversation : moins de demandes d'extraits manuels de la bibliothèque,
mais aucune mesure comparative contrôlée du quota. Le miroir reste
figé et ne contient pas les lots locaux en cours ; les retours du compilateur
ont nécessité plusieurs correctifs, notamment conversions, simplification,
indices, projections et style Lean. Les builds et l'audit locaux restent
indispensables ; aucun accès direct à cette installation n'est revendiqué.
Le coût estimé par quotas utilisateur est indicatif, non une mesure causale.
Améliorations de regroupement et ciblage à réexaminer avec l'utilisateur ;
aucune modification durable de METHODOLOGIE.md.

## Suite
Clôture d'IX.I et pause à la demande explicite de l'utilisateur, après
installation de ce bilan. IX.J reste la prochaine orientation du programme
prévisionnel ; lire les publications originales et Mathlib, préciser les
objectifs et les soumettre avant formalisation. Aucun travail IX.J engagé.
