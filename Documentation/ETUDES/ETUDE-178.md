# Lot 178 — IX.I.4 : estimation stricte de transfert par coupures

## Retour 177/177a
ReductionPerfectionArithmetic (2188 jobs, 6,8 s) : 3 déclarations ;
correctif ReductionPolarTransformations (2188 jobs, 6,8 s) : 5
déclarations. Builds ciblés et contrôles d'axiomes réussis, axiomes
usuels uniquement, aucun avertissement rapporté. Total IX.I : 138
déclarations validées ciblées. Audit global différé.

## B02 (6.16), preuve de (6.18)–(6.19)
Le point difficile est la borne stricte sur A(e,e)-A(e,f), avec choix
ordonné des deux arêtes et exclusion des imperfections triviales.
Le texte original, p. 326, relu au lot 177, raisonne par suppression
d'une arête dans une complétion, en utilisant les cas d'égalité.
Nous reformulons cette même estimation directement dans la complétion
avec le flux unitaire de source orientée e. Cette reformulation
réutilise le principe du maximum et le bilan de coupure déjà prouvés,
sans ajouter de théorie de flots ou d'hypothèse de planéité.

Pour un seuil c, S={v | c<u(v)}. Toute arête traversant S a un
courant sortant de valeur absolue strictement positive : ses deux
potentiels sont de part et d'autre du seuil. Si S contient la source
positive mais non la source négative, le bilan de flux est exactement
1, donc la somme des courants absolus traversant S est 1.

Appliquons cela au potentiel de courant unitaire entre les extrémités
x,y de e, avec u(y)≤u(v)≤u(x) et u(y)<u(x). Écrivons i_e=u(x)-u(y),
i_f=u(tail f)-u(head f). Alors i_e-i_f≥0. Si i_f<0, choisir
c=u(tail f) : la coupure traverse e et f, leurs contributions sont
i_e et -i_f. Si une troisième arête la traverse, sa contribution
strictement positive donne i_e-i_f<1. Si i_f≥0, choisir c=u(y) :
e traverse la coupure, la présence d'une arête hors du couple donne
i_e<1, d'où la même borne. L'hypothèse structurelle intermédiaire
est donc : toute coupure traversée par e contient une arête hors
du couple {e,f}. Elle ne sera pas une hypothèse non justifiée du
théorème final : il faut encore la déduire dans la complétion de
l'exclusion des coupures triviales du réseau original, avec non-nullité.

La borne inférieure stricte est obtenue par la positivité de la forme
bilinéaire déjà validée : la somme des deux différences (e,f) et
(f,e) vaut la forme quadratique sur la différence des sources
orientées. Si les sources diffèrent, elle est strictement positive.
Au moins une des deux différences est alors positive. Ceci évite
un principe du maximum strict non valable en général.

## Sources et périmètre
Consultations ciblées au commit 169 : Cuts, PotentialBounds,
Dirichlet, EdgeReorientation. Réutilisation de la forme positive de
TransferForms (172b), des identités de 171a et de la positivité
diagonale de 173a. Pas de nouveau développement théorique autonome :
il s'agit des estimations de la démonstration de B02 exprimées
par les outils déjà présents. Cinq déclarations candidates dans
Reseaux/TransferCutBounds. Étapes suivantes : lien entre non-trivialité
et hypothèse de coupure, choix d'orientation, passage entier et
répétition de l'adjonction polaire jusqu'au lemme 6.17.
6.16, 6.20 et 6.21 restent ouverts dans leur intégralité. Contrôle
ciblé uniquement, aucune source antérieure modifiée.

## Retour 178 et correctif groupé 178a
2191 jobs, 1,5 s, build réussi et 5 déclarations aux axiomes usuels.
Un seul avertissement de variable de section inutilisée dans
groundedTransfer_edge_difference_sum_pos ; ajouter omit DecidableEq E
devant la déclaration. Validation sans avertissement à confirmer.
