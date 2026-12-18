# Lot 179 — IX.I.4 : structure des imperfections et inégalité (6.19)

## Retour 178 et correctif 178a
Build TransferCutBounds réussi (2191 jobs, 1,5 s), 5 déclarations
avec axiomes usuels. Validation complète différée pour un seul
avertissement de variable de section inutilisée dans
groundedTransfer_edge_difference_sum_pos. Correctif 178a : retirer
l'instance DecidableEq E de cette seule déclaration par omit, sans
désactivation du linter, ni modification de l'énoncé mathématique.
Recompiler avant les nouveaux modules. Total ciblé sans avertissement
avant cette correction : 138.

## B02 (6.16), exclusion du cas d'égalité de (6.18)
Suite de la lecture du texte original p. 326 (études 177–178).
On note NoPolarPairCut l'absence de coupure dont les deux seules
arêtes sont e,f et dont les pôles sont du même côté. C'est l'une des
deux exclusions de trivialité du texte (l'autre : mêmes extrémités).
Le flux polar d'une coupure ne séparant pas les pôles est nul, par
le bilan de divergence. Une coupure à une seule arête dans ce cas
ne peut donc porter de courant non nul.

Dans la complétion, supposons qu'une coupure traversée par l'ancien
indice e ne contienne aucune arête hors de {e,f}. L'arête nouvelle
n'est pas dans la coupure : les pôles sont donc du même côté. Les
arêtes originelles traversant la coupure constituent soit {e}, soit
{e,f}. Le premier cas contredit la non-nullité du courant complet
de e, le second NoPolarPairCut. Ainsi la borne stricte de 178
s'applique dans la complétion, et de même à f. La propriété
NoPolarPairCut est préservée par adjonction polaire.

## B02 (6.18)–(6.19), passage entier
Dans un réseau connexe, pour deux courants complets orientés égaux
J_e=J_f, la divisibilité du mineur de transpedances validée en 172b
donne C | J_e*(A(e,e)-A(e,f)), C étant le nombre d'arbres.
Si 0 < A(e,e)-A(e,f) < C, la magnitude de cette différence entière
est strictement entre 0 et C. Si gcd(C,|J_e|)=1, le lemme d'Euclide
impliquerait que C divise cette magnitude, contradiction. Dans la
complétion, la différence de coefficients normalisés M(e,e)-M(e,f)
est strictement inférieure à 1 selon 178. La positivité de la somme des
deux différences, si les sources signées diffèrent, permet d'en choisir
une strictement positive (éventuellement échange e,f). Les courants
anciens sont invariants (177a) et C=H+V (PolarTreeDuality). Ceci donne
gcd(H+V,|J_e|)>1 dans le cas des courants signés égaux.

Le choix d'orientation pour des modules égaux, l'identification de
sources distinctes en l'absence de parallélisme et la répétition de
l'adjonction (puis 6.17) restent à intégrer. On ne prétend pas avoir
déjà formalisé 6.16 dans sa totalité ni les corollaires 6.20/6.21.

## Ressources et candidats
Réutilisation des modules 177a, 178 et PolarTreeDuality, Cuts,
EdgeReorientation (sources consultées précédemment). Mathlib au
verrou : Data/Nat/GCD/Basic (Coprime.dvd_of_dvd_mul_left) ;
Lean au commit 819816b2..., Init/Data/Int/Order (natAbs_of_nonneg,
natAbs_pos). Sept déclarations candidates dans ImperfectionCutStructure
(dont la définition), quatre dans ImperfectionTransferArithmetic.
Validation ciblée séquentielle des dépendances, audit global différé.

## Retour confirmé 178a et 179
178a : 2191 jobs, 7,0 s, 5 déclarations ; ImperfectionCutStructure :
2192 jobs, 1,4 s, 7 déclarations ; ImperfectionTransferArithmetic :
2194 jobs, 1,4 s, 4 déclarations. Succès des builds et des contrôles
d'axiomes, axiomes usuels uniquement, aucun avertissement rapporté.
Audit global différé.
