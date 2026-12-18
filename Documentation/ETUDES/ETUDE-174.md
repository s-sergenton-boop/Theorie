# Lot 174 — complément IX.I.2 et premières réductions IX.I.3

## État préalable

173a compilé : 2153 jobs, 7,2 s pour TransferContraction, 9 déclarations
contrôlées, seuls axiomes usuels, aucun avertissement rapporté. La
correction 173a portait exclusivement sur la position d'une docstring.
Total ciblé 95 déclarations depuis 171 ; référence globale 169 inchangée.

## IX.I.2 — version entière des opérations de mineurs

Sources de Theorie consultées en lecture seule au commit 169 :
Graphes/GraphicTutte, TutteMinors, GraphicTreeBases, RootedForests,
TreeDuality ; Reseaux/RootedSelections, ElectricalArithmetic,
DeterminantDirichlet, PolarTutte, PolarConnectivity. Modules 171a–173a
lus depuis les candidats locaux et leurs rapports.
Réutilisation des lois de Tutte (cas ordinaire et pont) et de la valeur
(1,1) sur les graphes connexes. Si la suppression d'une arête
non-boucle déconnecte, son déterminant réduit entier est nul : le
nombre d'arbres est zéro. La contraction reste connexe. Si ses
extrémités restent reliées après suppression, tout chemin d'origine
se transporte en remplaçant l'arête supprimée par un chemin.
Pour e=xy, H=nombre d'arbres, A=transpedance complète :
H_del + A(xy,xy)=H (sans connexité du réseau supprimé) ;
H_del+H_contract=H pour e non-boucle. Ainsi H_contract=A(xy,xy).
La transformation réelle de 173a entraîne
H*A_contract(p,q)=A(xy,xy)A(p,q)-A(p,xy)A(xy,q),
avec p,q transportés. Sous connexité après suppression, l'identité
entière correspondante est
H*(A(p,q)-A_del(p,q))=A(xy,xy)A(p,q)-A(p,xy)A(xy,q).
Enfin identification d'une paire distincte sans arête préexistante :
adjonction d'une arête fraîche puis contraction ; substitution dans
les deux formules réelles de 172b et 173a. La diagonale positive rend
licites les dénominateurs. Boucles : l'identité de dénombrement pour
suppression vaut également ; la version réelle de contraction était
déjà traitée 173a, la formule H_contract=A(xy,xy) ne vaut pas pour
une boucle. Le pont est traité pour le comptage mais non par une
formule d'inverse de suppression singulière.

7 déclarations candidates dans IntegerTransferMinors. Réutilisation,
et non redémonstration, des compléments de Schur via les identités
matricielles de 172b. B02 (2.34), (2.37), objectifs 170 ; résultat de
De Jong–Shokrieh 2022, th. 8.2, consulté en 173.

## IX.I.3 — définition et premières propriétés de la réduction

B02, article original, p. 316 (après 2.14) : définition de la réduction
comme PGCD des courants complets, égalité avec le PGCD des différences
de potentiel complètes, débit réduit C/p. Relecture p. 325 (§6.1,
6.11–6.12) et début p. 326 (6.13–6.16) dans le texte original, sans
nouvelle lecture intégrale. Voir objectifs 170 ; les réserves relatives
aux hypothèses de 6.11/6.21 demeurent. Le nouvel objet m est un PGCD sur
les indices d'arêtes (magnitudes des transpedances entières), pas le
PGCD des dimensions primitives. On conserve les courants signés.
Sources du projet consultées : PotentialDenominators,
GroundedIntegerSystems, CriticalGroup, CriticalGroupCard,
PolarGenerators et Interfaces/PrimitiveCriticalGroupCard ; les index
confirment Interfaces/PrimitiveElectricalArithmetic. Les chemins supposés
Reseaux/GroupesCritiques/{GroundedIntegerSystems,PrimitiveElectricalArithmetic,PotentialDenominators}.lean,
Reseaux/PrimitiveElectricalArithmetic.lean et Reseaux/SpanningTrees.lean
ont renvoyé 404. Les imports et listes ont permis de retrouver
Reseaux/GroundedIntegerSystems, Reseaux/PotentialDenominators et
Interfaces/PrimitiveElectricalArithmetic (index seulement pour ce
dernier) ainsi que les résultats sur les arbres dans TreeDuality et
RootedSelections ; aucun contenu supposé à partir d'une erreur. Rappel :
la précédente étude 170 rapportait déjà les acquis de PrimitiveElectricalArithmetic. Le pont vers le groupe
critique reste à établir au prochain lot. API Mathlib verrouillée
Algebra/GCDMonoid/Finset et Data/Int/Basic consultées : gcd de famille,
dvd_gcd_iff, gcd_ne_zero_iff, gcd_div_eq_one, Int.natCast_dvd.

10 déclarations candidates dans CurrentReduction : J_e complet,
m=PGCD des |J_e|, caractérisation des diviseurs communs, m>0 sous
connexité et pôles distincts (sinon tous courants nuls, contradiction
avec la positivité de la résistance), PGCD des magnitudes réduites
égal à 1 (Mathlib). Le potentiel unitaire multiplié par H/m possède
des différences d'arête entières via J_e/m, et il est nul au sol.
Réutiliser clearsDenominators_grounded_iff pour son intégralité.
La divergence de ce potentiel au pôle source est H/m, entière par
divergence_integral_of_current_integral ; sa tension polaire est V/m,
entière. En conséquence m divise H et V. Les dimensions réduites,
la minimalité de H/m et l'identité avec l'ordre et l'index critiques
demeurent à formaliser, puis les liens aux pavages compatibles.
Pas de nouvelle définition de groupe critique. Pas de passage à
IX.I.4 prématuré, aucune interprétation algorithmique de T16.

17 déclarations candidates au total, dans deux modules indépendants.
Compilations ciblées séquentielles, axiomes et avertissements contrôlés ;
aucun audit global anticipé selon 116/125. Aucun fichier Lean historique
modifié. IX.I.2 à considérer achevée dans son périmètre principal
uniquement après la validation du complément entier et de la
relecture des hypothèses.

## Retour 174 — correctif 174a

Installation des 12 fichiers confirmée (REPRISE : 9681 caractères).
Les deux compilations ciblées échouent ; aucun avertissement rapporté.
IntegerTransferMinors : les quatre premières déclarations impriment
les axiomes usuels seulement. Les deux identités entières restent
bloquées par des dénominateurs écrits avec tail/head au lieu des noms
locaux x/y ; les formes normalisées de ring ne coïncident pas.
L'identification de paire échoue à la réécriture sous le nom local H.
Spécialiser explicitement les deux formules avec les mêmes arguments,
développer H par change et utiliser les quatre réécritures précises
d'adjonction, puis simplifier algébriquement t-t*r/(1+r)=t/(1+r).
CurrentReduction : les sept premières déclarations impriment les
axiomes usuels seulement ; les deux erreurs propres proviennent de
la non-définitionnalité de (↑(1 : ℕ) : ℝ) et (1 : ℝ) dans change.
Réécriture de Nat.cast_one et one_mul en amont. L'axiome sorryAx
imprimé pour les déclarations affectées et le consommateur de la
preuve inachevée n'est pas une validation. Les 17 énoncés demeurent
inchangés ; aucune nouvelle direction ni compilation globale.

## Retour 174a et correctif 174b
CurrentReduction : 2154 jobs, 1,4 s, build ciblé réussi, 10 déclarations contrôlées, axiomes usuels, aucun avertissement rapporté. IntegerTransferMinors : une seule erreur No goals to be solved, ligne 164, ring superflu après field_simp. 174b retire cette seule ligne ; validation conditionnée au nouveau build. Voir étude 175 pour le lancement groupé.
