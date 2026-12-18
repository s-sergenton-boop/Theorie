# Lot 175 — IX.I.3 : dénominateurs exacts et réduction critique

## Retour 174a et correctif 174b

CurrentReduction compilé (2154 jobs, 1,4 s), 10 déclarations contrôlées,
axiomes usuels seulement, aucun avertissement rapporté. La preuve
d'intégralité et les deux divisibilités sont ainsi validées ciblées.
IntegerTransferMinors : les six autres déclarations impriment les
axiomes usuels ; l'unique erreur est « No goals to be solved »,
ligne 164. field_simp avait achevé la preuve de contraction entière.
174b supprime seulement le ring devenu superflu ; aucun énoncé ni
autre preuve modifiés. Le build ciblé et le contrôle de ses axiomes
doivent encore réussir ; la validation de ce module ne peut être
présumée. Le lancement groupé 174b/175 évite une intervention distincte.
Les validations sont rapportées séparément : la suite IX.I.3 dépend
de CurrentReduction validé, pas d'IntegerTransferMinors.

## Résultat mathématique

B02 (1940), p. 316 après (2.14), définition de la réduction et du débit
réduit H/m ; lecture 174 consignée. Pour H=nombre d'arbres, m=PGCD des
courants complets, p=potentiel de courant unitaire mis à la masse :
D libère les dénominateurs de p si et seulement si H divise D*m.
En effet, l'intégralité des D fois le potentiel équivaut à celle des
courants (propagation par chemins) ; pour chaque arête, elle équivaut
à H | D*J_e. Passer aux magnitudes, puis au PGCD des produits en
réutilisant Finset.gcd_mul_left de Mathlib. Sous pôles distincts et
connexité, 0<m et m|H, donc D est un multiple de H/m exactement.
La classe polaire du conoyau est annihilée précisément par ces D
(ancien théorème polarClass_nsmul_zero_iff_clears) ; son ordre est
H/m et le produit ordre*index=H donne index=m. Aucune nouvelle
construction de groupe, aucune hypothèse de cyclicité ni planéité.
H=m*w, F=m*h, avec w=H/m et h=F/m ; le PGCD des dimensions complètes
vaut m*gcd(w,h). Ceci ne prouve pas encore la forte divisibilité
gcd(w,h)|m du corollaire 6.13 de B02, étape IX.I.4.
Pour le réseau de niveaux d'un pavage primitif, la relation index =
multiplicateur des dimensions était déjà démontrée : on identifie
donc le PGCD intrinsèque des courants complets à ce multiplicateur
et relie les comptages aux dimensions. Pas de quotient/redéfinition
de la notion géométrique de primitivité.

## Ressources effectivement consultées

Sources du projet au commit 169 :
Reseaux/PotentialDenominators, ElectricalArithmetic,
Reseaux/GroupesCritiques/CriticalGroup, CriticalGroupCard,
Interfaces/PrimitiveCriticalGroup, PrimitiveCriticalGroupCard,
PrimitiveElectricalArithmetic ; listings Reseaux/GroupesCritiques
et Interfaces. Les résultats critiques et ceux sur la primitivité
des pavages sont réutilisés, pas reconstruits. Modules 174a lus
depuis le candidat local préparé, confrontés au rapport.
Mathlib au commit verrouillé : Algebra/GCDMonoid/Finset
(gcd_mul_left), GroupTheory/OrderOfElement (ordre), et Lean4
src/Init/Data/Nat/Dvd.lean au commit de l'outil (div_mul_cancel,
dvd_of_mul_dvd_mul_right, mul_dvd_mul_right).
Pas de lecture nouvelle d'une publication scientifique revendiquée :
la définition de B02 et les objectifs 170–174 fondent la spécialisation,
la relation critique est une identification des objets déjà formalisés.
Pour la suite, les hypothèses du théorème 6.16 et des corollaires
6.20/6.21 restent à examiner selon les réserves de l'étude 170.

6 déclarations candidates dans Reseaux/GroupesCritiques/CurrentReductionCritical,
2 dans Interfaces/PrimitiveCurrentReduction, dépendant des premières.
Pas d'audit global avant la clôture selon 116/125. Aucun fichier
historique ni dépendance mis à jour. 174b et les deux modules 175
restent à valider localement.

## Retour confirmé 174b/175
174b : IntegerTransferMinors (2160 jobs, 3,9 s), 7 déclarations ; 175 : CurrentReductionCritical (2179 jobs, 1,6 s), 6 déclarations, PrimitiveCurrentReduction (2629 jobs), 2 déclarations. Builds ciblés et contrôles d'axiomes réussis, axiomes usuels seulement, aucun avertissement rapporté. Audit global différé.
