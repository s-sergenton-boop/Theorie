# Lot 181 — IX.I.4 : conséquences géométriques de B02 (6.20), (6.21)

## Retour 180a et correctif 180b
ImperfectionReorientation : 2198 jobs, 6,7 s ; 7 déclarations,
build ciblé et contrôle d'axiomes réussis, aucun avertissement rapporté.
ImperfectionReduction : 2199 jobs, 1,4 s ; les 5 déclarations compilent
avec les axiomes usuels. Neuf avertissements concernent les noms de
prémisses du type universel de l'induction ; ils apparaissent dans le
type déclaré mais ne sont pas référencés par les prémisses suivantes.
Les remplacer par des binders anonymes, sans supprimer les hypothèses
ni désactiver le linter. Le corps de preuve reste inchangé avec ses
noms introduits explicitement. Validation sans avertissement à confirmer.
Le théorème 6.16 est désormais compilé, avec contrôle d'axiomes réussi.

## Passage géométrique
B02, §§6.16–6.21 : étude originale et qualifications 170, 177–180.
L'identité validée 174 donne J_e=H_tree*i_e pour le courant unitaire
mis à la masse (H_tree est le nombre d'arbres, non la hauteur).
Si le potentiel géométrique p/c est de courant unitaire, avec c≠0,
J_e=H_tree * current(p,e)/c. Les arêtes de courant non nul ont donc
J_e non nul, et l'égalité des magnitudes géométriques implique
l'égalité des magnitudes entières. L'injectivité des magnitudes
actives est transmise au potentiel géométrique.

Pour deux complétions polaires orthogonales à courants communs, le
bilan croisé déjà formalisé donne le flux W au pôle haut et zéro
à l'intérieur, car q(r)-q(l)=W. Ainsi p/W est le potentiel unitaire.
On applique le critère de perfection existant dans PolarReconstruction
sur les indices de courants non nuls. Cela donne les conséquences
géométriques de 6.20 et 6.21 qualifié, avec les exclusions explicites
des imperfections triviales et les autres hypothèses de reconstruction.
La positivité des forêts est déduite de l'accessibilité aux pôles.
Une interface supplémentaire applique le même critère à un pavage
déjà donné et un réseau compatible indexé par ses pièces. Le cas du
carré n'exige pas de notion supplémentaire : il est une spécialisation
du rectangle. Pas de nouvelle classification des pavages.

## Ressources effectivement consultées
Interfaces/PolarReconstruction (reconstructedTiling_isPerfect_iff),
PrimitivePotentialDenominators, LevelNetwork, LevelDirichlet,
LevelPresentation, ComponentNetwork, PrimitiveElectricalArithmetic,
PrimitivePolarIndex, LevelOrderBounds, Reseaux/PolarPotentials,
PolarCrossIncidence, PotentialDenominators, EffectiveResistanceProperties
au commit 169. Réutilisation des résultats 174, 175, 176 et 180a.
Lean au verrou : Int.natAbs_of_nonneg et Int.ofNat_natAbs_of_nonpos.
Deux déclarations dans PerfectionCurrentInterface, trois dans
Interfaces/PerfectionArithmetic. Correctif 180b groupé ; builds
ciblés en séquence. Après validation, bilan scientifique et audit
global selon 116/125 avant clôture et préparation d'IX.J.

## Retour 181, correctif 181a
180b : ImperfectionReduction, 2199 jobs, 6,8 s, cinq déclarations
validées ciblées, axiomes usuels, aucun avertissement rapporté.
PerfectionCurrentInterface : trois erreurs, lignes 39 et 43
(coercitions des magnitudes naturelles et entières), ligne 46
(membre de Set.InjOn sous forme d'une application lambda empêchant
la réécriture). Correctif : transporter explicitement l'égalité
entière par la coercition dans ℝ et réduire le cast naturel ;
expliciter l'égalité des magnitudes avant rw. Aucun énoncé ni
hypothèse modifié, aucun linter désactivé. PerfectionArithmetic
n'a pas encore été compilé. Recompiler ces deux modules ; si les
contrôles ciblés réussissent sans avertissement, lancer l'audit
global standard Verifier.sh --audit. La clôture documentaire
restera conditionnée au résultat global. Demande utilisateur :
pause après clôture d'IX.I, ne pas engager IX.J.

## Retour confirmé 181a, correctif 181b
PerfectionCurrentInterface : 2200 jobs, 6,8 s, deux déclarations
validées ciblées, axiomes usuels. PerfectionArithmetic : une seule
erreur de réécriture sur une égalité sous lambda ; expliciter cette
égalité avec change avant rw. Audit global différé ; voir étude 182,
compléments et tests avant clôture.
