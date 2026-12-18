# Lot 177 — IX.I.4 : lemmes préparatoires de B02 (6.11), (6.17)

## Validation 176

Rapport local : ReductionDivisibility, 2187 jobs, 6,8 s,
8 déclarations contrôlées ; PrimitiveReductionDivisibility,
2638 jobs, 2 déclarations. Succès des builds et des contrôles
d'axiomes (usuels uniquement), aucun avertissement rapporté.
130 déclarations ciblées validées depuis 171. Pas d'audit global.

## Lecture scientifique

B02, Brooks–Smith–Stone–Tutte (1940), The Dissection of Rectangles
into Squares, pp. 325–326, (6.11), (6.16)–(6.19), relus dans
l'article original. (6.11) utilise (2.37), (2.33), (2.35) et
la positivité (3.14). La positivité après suppression suppose
la connexité du réseau restant. Nous ne généralisons pas ce
résultat aux boucles ni aux ponts déconnectants (étude 170).

1. Si le courant complet d'une arête est nul et la suppression
   conserve la connexité, la mise à jour de rang un laisse le
   potentiel unitaire mis à la masse inchangé. Le nombre d'arbres
   après suppression libère ses dénominateurs. Le théorème 175 des
   dénominateurs exacts donne H/m | H', où 0 < H' < H si
   l'arête n'est pas une boucle (déletion-contraction 174b avec
   positivité du nombre d'arbres contractés). Donc m>1.
   C'est la version explicitement qualifiée de 6.11.
2. (6.17) : si pour tout n>0, gcd(H+nV,t)>1, avec t non nul,
   prendre N produit des premiers divisant t mais pas H, y
   compris le cas du produit vide égal à 1. Choisir un premier
   p divisant gcd(H+NV,t). Si p ne divise pas H, il appartient
   aux facteurs de N, contradiction. Donc p divise H, mais ne
   divise pas N ; il divise V. Cela fournit la dernière étape
   arithmétique de 6.16 via 6.15. Les inégalités de PGCD sont
   des hypothèses de cette étape seulement, non des hypothèses
   à conserver dans le théorème final d'imperfection.
3. En adjoignant une arête polaire, le mineur de transpedances
   172b avec source polaire s'annule à droite, donc toutes les
   transpedances de cette source restent égales. Cela conserve
   les courants complets des anciennes arêtes et le comptage
   des forêts aux pôles (tension complète), comme en (2.36).
   Le comptage H+V après une adjonction est déjà établi par
   Network.card_polarTrees_eq_add ; ne pas le redémontrer.
   La répétition de cette adjonction devra conserver également
   les propriétés structurelles du couple d'arêtes imparfaites.

## Ressources effectivement consultées

B02, texte original aux passages indiqués, y compris (3.14).
Sources de Théorie : Reseaux/PolarTreeDuality et
Reseaux/PolarEdgeCompletion (commit 169), modules des lots
171a, 172b, 174a/b, 175 et 176. Réutilisation des comptages,
de la suppression-rang un et du dénominateur exact.
Mathlib au verrou : Data/Nat/PrimeFin (primeFactors,
mem_primeFactors), Data/Nat/Prime/Basic (Prime.dvd_mul,
prime_dvd_prime_iff_eq) ; Lean au commit 819816b2...,
Init/Data/Nat/Dvd (dvd_add_iff_left/right,
dvd_mul_right_of_dvd). Recherche ciblée de dvd_finset_prod_iff
dans Mathlib sans résultat du connecteur ; petit lemme spécialisé
au produit d'un ensemble fini de nombres premiers.

## Périmètre candidat

3 déclarations dans ReductionPerfectionArithmetic, 5 dans
ReductionPolarTransformations. Reste à prouver la partie centrale
de 6.16 : borne stricte de transpedance et caractérisation des cas
d'égalité par une coupure, ainsi que l'orientation des arêtes et
la répétition de la complétion. Les critères de perfection
6.20/6.21 restent ouverts. Aucune hypothèse d'imperfection
n'est introduite comme axiome. Builds ciblés seulement.

## Retour 177, correctif 177a
ReductionPerfectionArithmetic : 2188 jobs, 6,8 s, build ciblé réussi,
3 déclarations contrôlées, axiomes usuels uniquement, aucun avertissement
rapporté. ReductionPolarTransformations : une seule erreur, ligne 63 :
simp n'a pas réécrit groundedTransfer pour G.deleteEdge e avec un lemme
spécialisé à l'alias local D. Les trois premières déclarations impriment
les axiomes usuels ; les deux dernières ont sorryAx à cause de cette
erreur. Le correctif remplace les deux occurrences de D dans la
réécriture par G.deleteEdge e et retire le let devenu inutile.
Aucun énoncé modifié, aucun affaiblissement des hypothèses, aucune
suppression de linter. Recompiler seulement le second module et
contrôler ses cinq déclarations ; audit global différé.

## Retour confirmé 177a
ReductionPolarTransformations (2188 jobs, 6,8 s), 5 déclarations :
build ciblé et contrôle d'axiomes réussis, axiomes usuels seulement,
aucun avertissement rapporté. Le lot 177 est validé au niveau ciblé
(8 déclarations). Audit global différé.
