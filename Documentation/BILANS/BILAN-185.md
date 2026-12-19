# Bilan 185 — IX.J.1 validée : réseaux électriques pondérés et test B

Date : 19 décembre 2026. Lot documentaire de clôture de la seule étape IX.J.1.
Référence publique inchangée : [183, ad8d08e](https://github.com/s-sergenton-boop/Theorie/commit/ad8d08e0060f511e329fa0174cddfeebbb86f70d).
Référence opérationnelle : installation locale ~/Theorie.

## Autorité, sources et périmètre

[Étude 184](../ETUDES/ETUDE-184-IX-J-1.md), programme A–H, littérature
Doyle–Snell, Lyons–Peres, de Jong–Shokrieh et acquis historiques déjà étudiés.
[Programme IX.I–IX.L](../PROGRAMME-IX-I-L.md). Le programme d'intégration
du test B a été soumis et approuvé par l'utilisateur. L'expertise indépendante
[test A](../ETUDES/ETUDE-185-TEST-A.md) est une source consultative, non une
autorité de décision. Le présent bilan ne prétend pas à une nouvelle lecture
exhaustive des publications originales : leurs lectures sont documentées en 184.

La production dans six conversations Instant (missions 006–011) a fourni
3 160 lignes Lean, 17 définitions, 199 théorèmes, 58 objectifs sur 58, compilés
sans erreur ni avertissement final d'après le compte rendu transmis.
Le test A a classé 184 déclarations A, 3 B, 1 C, 28 D ; 230 contrôles axiomatiques,
9 vérifications #check et 23 empreintes de préservation réussis, aucune
recompilation. Le test B a étudié les six sources et retenu 215 déclarations
du laboratoire, plus un certificat inédit ; 17 définitions et 199 théorèmes
finalement ajoutés. Le classement du test A n'est pas le nombre de preuves
effectivement réécrites : les conséquences de la convention de transfert
ont aussi nécessité des ajustements de preuves et d'énoncés équivalents.

[Registre d'intégration et correspondance exhaustive](../ETUDES/ETUDE-185-INTEGRATION.md).
Les missions expérimentales demeurent intactes dans ~/TheorieLaboratoire.

## Acquis mathématiques certifiés

| Bloc | Objectifs | Acquis |
| --- | ---: | --- |
| A | 10/10 | Factorisation B diag(c) Bᵀ, identité des coefficients, symétrie, sommes nulles, linéarité, boucles, réorientation, changement d'anneau, unité et réduction. |
| B | 9/9 | Ohm, Kirchhoff, conservation, parcours fermés et circulations, Green, énergies, semi-positivité, noyau et composantes. |
| C | 7/7 | Laplacien réduit défini positif et inversible sous accessibilité, réciproque de singularité, problème de Dirichlet, inverse, source équilibrée, unicité modulo constante sur réseau connexe. |
| D | 5/5 | Identité variationnelle, minimum, égalité et unicité, principe maximum/minimum et bornes électriques. |
| E | 5/5 | Décomposition de Thomson, minimum, égalité et caractérisation par orthogonalité résistive. |
| F | 11/11 | Potentiel unitaire, conductance effective, résistance sous connexité des pôles, flot unitaire, minima, symétrie, homogénéité, Rayleigh. |
| G | 7/7 | Inverse réduit, bilinéarité, réciprocité, indépendance de la masse, énergie croisée, résistance et transferts. |
| H | 4/4 | Compatibilité unitaire, réorientation, transport rationnel–réel, cinq familles de certificats. |

E5 : les deux déclarations Network.exists_weightedGroundedPotential (008)
et Network.weightedCurrent_eq_iff_orthogonal_of_same_divergence (009),
reliées par Network.incidence_weightedCurrent, assurent existence pour une
source équilibrée sur réseau accessible à la masse et caractérisation du
courant parmi les flots de même divergence, pour c>0. Cette dernière
caractérisation ne réclame pas de connexité lorsque le potentiel est donné.
Network.weightedCurrent_loop assure le cas des boucles. Aucune nouvelle preuve
d'E5 nécessaire ; couverture composée et non promesse de résultat futur.

### Conventions et hypothèses

- Les identités du laplacien sont algébriques sur anneau commutatif, les
  assertions de positivité/variation sur les réels avec les hypothèses
  appropriées (semi-positivité pour c≥0, coercivité sous c>0).
- L'accessibilité de la frontière S signifie que toute composante rencontre S ;
  elle ne se confond pas avec la connexité globale. Le cas non accessible
  est explicitement singulier. La solution totalisée par inverse réduit ne
  possède la spécification de Dirichlet que sous les hypothèses certifiées.
- La conductance effective peut être nulle lorsque les pôles sont déconnectés,
  même si les sommets rejoignent au moins l'un des pôles. La résistance réelle
  et le flot unitaire exigent des pôles distincts et reliés. On n'interprète
  jamais l'inverse totalisé de zéro comme une résistance physique nulle.
- Conformément à IX.I, weightedSourceTransfer c g s t : s injecté, t mesuré ;
  expression t_gᵀ L_(c,g)^(-1) s_g. Les formes sont totalisées algébriquement ;
  l'interprétation électrique intrinsèque demande c>0, sol accessible,
  sources équilibrées. La réciprocité de potentiel est symétrique,
  tandis que weightedCurrentTransfer c g e f = c_f Z_c(e,f), non généralement
  symétrique. La réciprocité pondérée est c_e Y_(f,e)=c_f Y_(e,f).
- Les résultats de Rayleigh traitent un même réseau et deux pondérations
  strictement positives ; pas de généralisation non prouvée à la suppression
  d'arêtes ni à l'énergie des flots avec conductances nulles.

### Régressions exactes

Série (2,3) : conductance 6/5, résistance 5/6, potentiel intérieur 2/5,
courants 6/5 sous tension unitaire et 1 sous courant unitaire.
Réseau mixte (2,3,7), arêtes opposées et boucle : conductance 5, résistance
1/5, courants (2,-3,0) et (2/5,-3/5,0). Le certificat supplémentaire
weightedMixed_transfer_convention prouve Z(0,1)=Z(1,0)=-1/5,
Y_(1,0)=-3/5 et Y_(0,1)=-2/5 (ordre des arguments injection, observation).
Les autres familles vérifient conductance nulle et absence de flot unitaire
pour pôles déconnectés, singularité faute d'accès à la frontière, et
compatibilité de la série unitaire avec les valeurs historiques.

## Architecture et adaptations

| Module | Déclarations | Contenu |
| --- | ---: | --- |
| [`WeightedLaplacian.lean`](../../Reseaux/WeightedLaplacian.lean) | 18 | laplacien pondéré complet/réduit sur anneau commutatif ; identités, orientation, morphisme, spécialisation |
| [`WeightedCurrent.lean`](../../Reseaux/WeightedCurrent.lean) | 15 | courant physique, loi d'Ohm, Kirchhoff, parcours fermés, Green |
| [`WeightedEnergy.lean`](../../Reseaux/WeightedEnergy.lean) | 17 | énergies, semi-positivité, noyau, composantes, orientation |
| [`WeightedReducedLaplacian.lean`](../../Reseaux/WeightedReducedLaplacian.lean) | 11 | positivité définie, (non-)inversibilité, déterminant, symétrie |
| [`WeightedDirichlet.lean`](../../Reseaux/WeightedDirichlet.lean) | 9 | problème aux limites, sources équilibrées, unicité, compatibilité |
| [`WeightedDirichletPrinciple.lean`](../../Reseaux/WeightedDirichletPrinciple.lean) | 9 | décomposition, minimum, égalité, troncature et bornes |
| [`WeightedThomsonPrinciple.lean`](../../Reseaux/WeightedThomsonPrinciple.lean) | 5 | orthogonalité résistive, minimum des flots, unicité |
| [`WeightedEffectiveResistance.lean`](../../Reseaux/WeightedEffectiveResistance.lean) | 26 | potentiel à deux pôles, conductance, résistance, normalisation et minima |
| [`WeightedEffectiveResistanceProperties.lean`](../../Reseaux/WeightedEffectiveResistanceProperties.lean) | 7 | symétrie, homogénéité, monotonie de Rayleigh |
| [`WeightedTransferForms.lean`](../../Reseaux/WeightedTransferForms.lean) | 24 | potentiels mis à la masse, formes de transfert, réciprocité et résistance |
| [`WeightedTransferCoefficients.lean`](../../Reseaux/WeightedTransferCoefficients.lean) | 12 | coefficients de potentiel et de courant, boucles, sol et réciprocité pondérée |
| [`WeightedCompatibility.lean`](../../Reseaux/WeightedCompatibility.lean) | 11 | raccordement aux réseaux unitaires et à IX.I |
| [`WeightedReorientation.lean`](../../Reseaux/WeightedReorientation.lean) | 10 | invariance électrique et transformation signée des transferts |
| [`SourceReorientation.lean`](../../Reseaux/SourceReorientation.lean) | 1 | source élémentaire réorientée, auxiliaire indépendant de la pondération |
| [`WeightedRational.lean`](../../Reseaux/WeightedRational.lean) | 13 | transport exact rationnel–réel des matrices et grandeurs électriques |
| [`ZeroExtendRational.lean`](../../Reseaux/ZeroExtendRational.lean) | 1 | extension par zéro et injection rationnel–réel |
| [`WeightedRegression.lean`](../../Reseaux/WeightedRegression.lean) | 27 | cinq familles de certificats et certificat supplémentaire des conventions de transfert |

Les réseaux restent indexés par les arêtes, autorisant boucles et parallèles.
Aucune modification de la structure Network ni des 311 anciens modules.
Les auxiliaires génériques pairSource_reorient et zeroExtend_ratCast sont
isolés en modules indépendants ; weighted_pairSource_reverse est éliminé,
au profit du résultat historique plus général pairSource_reverse.
Les certificats conservent l'espace de noms Theorie.Reseaux.Elementary et
sont groupés dans WeightedRegression, selon la convention des régressions IX.I.
Aucun import du laboratoire dans la bibliothèque.

## Registre des opérations et difficultés du test B

| Commande transmise et exécutée | Opération | Résultat |
| --- | --- | --- |
| B-001 | Préflight | 311 sources historiques, 4 documents 184, 20 empreintes laboratoire ; 6 copies concordantes ; aucune compilation. |
| B-002 | Installation de 17 modules ; première cible WeightedRegression | 1 compilation ciblée échouée ; seul nouveau certificat de transfert : échec de simplification de l'égalité des sources, sorryAx transitoire détecté ; 184/216 noms vus, aucune promotion. |
| B-002a | Correctif d'un bloc de preuve (égalité point par point sur Bool) ; quatre cibles séquentielles | 4 builds réussis ; 216/216 contrôles axiomatiques usuels, aucun avertissement ; aucune invocation axiomatique séparée. |
| B-003 | Contrôle consolidé avec garde comparative avant promotion | Build global réussi, audit historique, témoins, inspection, zéro anomalie/divergence ; garde 5031 constantes historiques et 5056 occurrences réussie. |
| B-004 | Présente clôture documentaire | Aucun Lean modifié, aucune compilation supplémentaire ; vérification d'empreintes et statut local. |

Total : cinq commandes utilisateur en comptant la présente clôture ; cinq
invocations de build ciblé (une échouée, quatre réussies) et un build global
incrémental via le pilote, soit six appels de build. Les deux invocations des
témoins, l'inspection exhaustive et l'audit historique inclus dans le contrôle
consolidé ne sont pas assimilés à des recompilations des sources du projet.
Le cache local est réutilisé. Il n'y a pas eu de réinstallation des modules
ni de changement de version/dépendance/pilote. La défaillance de B-002 relève
du nouveau certificat préparé lors de l'intégration, et non d'une preuve
expérimentale. Les journaux complets et reçus restent locaux :
temp/testB-IXJ1/initial.json, candidat.json, candidat-002a.json,
B002-resultat.json, B002a-resultat.json, B003-resultat.json et journaux B002–B003.

## Certification consolidée B-003

Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6) ;
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 ; verrou 183 inchangé.
Rapport : temp/controle134-xmt97a2i/rapport.json ;
SHA-256 c3f9274a751e0323ae44bc593a74492f826d1d7552134ca0a1d952e05a3d0122.
Comparaison détaillée : testB-preservation.json dans le même dossier,
enregistrée et couverte par les empreintes du rapport avant promotion.

| Indicateur | 183 | B-003 / 185 |
| --- | ---: | ---: |
| Modules | 311 | 328 |
| Imports directs | 660 | 690 |
| Redondances d'imports signalées | 30 | 34 |
| Déclarations sélectionnées | 3 161 | 3 377 |
| Constantes distinctes inspectées | 5 031 | 5 338 |
| Occurrences inspectées | 5 056 | 5 364 |
| Avertissements historiques | 0 | 0 |
| Anomalies / divergences | 0 / 0 | 0 / 0 |

3190 jobs, LAKE_BUILD=OK (6 s), AUDIT=OK 3377 déclarations.
307 nouvelles constantes dont 216 déclarations sélectionnées nouvelles et
91 autres constantes générées, non équivalentes à 91 nouveaux objectifs.
Toutes les 5031 constantes historiques et 5056 occurrences historiques
préservées ; écart de comparaison 0, variation d'affichage 0.
Les 17 occurrences multiples/18 origines à signaler relèvent des catégories
d'inspection du pilote ; aucune anomalie détectée. Un corps différent parmi
les variantes et une origine externe sont signalés par le pilote, comme en
183 ; ce ne sont pas des changements d'une déclaration historique.
Axiomes usuels uniquement : propext, Classical.choice, Quot.sound.
Le rapport public Documentation/Audit reste celui de 183 jusqu'à publication
autorisée à la clôture d'IX.J ; le contrôle local est désormais B-003.

## Appréciation méthodologique et limites

L'utilisateur rapporte aucune consommation détectée du quota hebdomadaire
dans les sept conversations Instant (production et expertise A). Aucune
mesure quantitative du quota du test B n'est disponible ici, donc ni
pourcentage d'économie ni extrapolation chiffrée. Les critères de qualité,
de préservation et de certification finale sont satisfaits pour IX.J.1 ;
la réduction des interventions manuelles est prometteuse pour ce cas,
mais la comparaison future doit tenir compte de la difficulté scientifique,
des échanges de fichiers et du coût propre du test A. Les temps des quatre
phases rapportées de B-003 sont respectivement 5,49 s (témoin), 1,06 s
(test-inspection), 16,0 s (historique), 24,11 s (inspection) ; ces mesures
ne sont pas les temps totaux de conversation. Les 91 constantes supplémentaires
ne doivent pas être comparées directement aux 14 auxiliaires identifiés
dans l'inventaire nominatif ciblé A, de périmètre différent.

La bibliothèque est validée au regard des 58 objectifs approuvés, non comme
preuve de toute la théorie générale des réseaux. Pas de réels étendus,
pondérations nulles pour les flots, matrices de projection des coupures,
théorème pondéré de la matrice-arbre, mineurs généraux ou théorème des
courants de transfert. IX.J.2–4 non engagées. T15 et T16 demeurent objectifs
scientifiques de long terme, T16 non réinterprété algorithmiquement.
Méthodologie inchangée ; aucune publication ni commit. Attendre les
instructions de l'utilisateur.
