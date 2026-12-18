# Lot 180 — IX.I.4 : assemblage de B02 (6.16), (6.20), (6.21)

## Retour 178a/179
178a : TransferCutBounds (2191 jobs, 7,0 s), 5 déclarations.
179 : ImperfectionCutStructure (2192 jobs, 1,4 s), 7 déclarations ;
ImperfectionTransferArithmetic (2194 jobs, 1,4 s), 4 déclarations.
Tous les builds ciblés et contrôles d'axiomes réussis, axiomes usuels
uniquement, aucun avertissement rapporté. Total IX.I : 154 déclarations
validées ciblées. Audit global différé.

## B02 (1940), §6, p. 326–327
Sources et réserves : études 170, 176–179, texte original relu.
Pour des courants signés égaux non nuls de sources distinctes et un
couple sans coupure triviale, 179 prouve gcd(H+V,|J_e|)>1 dans une
complétion. 177a conserve les courants des anciens indices et V ;
179 conserve l'absence de coupure triviale. Induction sur le nombre
d'adjonctions, avec type d'indices universellement quantifié pour
passer de E à Option E, donne gcd(H+nV,|J_e|)>1 pour tout n>0.
Le lemme 6.17 et la réduction 6.15 concluent m>1.

Le choix d'orientation du texte est formalisé : le laplacien entier
est invariant par réorientation (ancienne reorient_incidence_product),
donc les transpedances à sommets fixés restent identiques. Les
courants complets changent uniquement de signe sur les indices
renversés, leurs modules et leur PGCD restent invariants. Les coupures
sont également invariantes. En orientant les courants négatifs en
sens inverse, les modules égaux deviennent des courants signés égaux.
Deux sources non nulles égales identifient les deux extrémités dans
le même ordre ; le non-parallélisme dans les deux orientations exclut
cette égalité. Cela donne (6.16) avec les deux exclusions de trivialité
explicites, pôles distincts et réseau connexe, couple non boucle,
courants complets non nuls et modules égaux.

Le corollaire (6.20) est exprimé par l'injectivité des magnitudes des
courants complets sur les indices actifs, dans un réseau sans boucle
et irréductible, sous exclusion des imperfections triviales sur les
paires actives. (6.21) : complexité première de la complétion entraîne
irréductibilité (176), d'où la même injectivité sous ces exclusions.
On conserve explicitement les hypothèses structurelles approuvées en
170 ; le texte de (6.21) sans restriction n'est pas généralisé aux
réseaux arbitraires. La positivité du comptage de forêts figure encore
comme hypothèse explicite. Le passage aux pièces géométriques via
les interfaces existantes sera examiné avant la clôture.

## Ressources et candidats
EdgeReorientation, ReducedLaplacian, Laplacian au commit 169,
lectures ciblées de leurs définitions/reorient_incidence_product,
reorient_reaches_iff ; résultats 172b, 176–179. Lean au verrou :
Int.natAbs_of_nonneg, Int.ofNat_natAbs_of_nonpos. Aucun nouveau
résultat original revendiqué. Module ImperfectionReorientation :
7 déclarations ; ImperfectionReduction : 5 déclarations.
Builds ciblés à effectuer, aucun audit global avant clôture.

## Retour 180, correctif 180a
Installation des dix fichiers confirmée. ImperfectionReorientation :
une erreur ligne 17 (la substitution a=d par simplification change
les termes des hypothèses hab et hn, qui ne sont alors plus appliquées
à ha) ; un avertissement ligne 70 (argument simp h inutilisé).
Le correctif substitue explicitement d dans le cas a=d avant norm_num,
et supprime uniquement l'argument de simplification superflu.
Aucun énoncé ni hypothèse modifié, aucun linter désactivé.
ImperfectionReduction n'a pas été compilé, sa dépendance étant
non validée. Relancer les deux builds ciblés en séquence.

## Retour 180a et correctif groupé 180b
ImperfectionReorientation : 2198 jobs, 6,7 s, 7 déclarations validées
ciblées. ImperfectionReduction : 2199 jobs, 1,4 s, 5 déclarations
compilées, axiomes usuels. Neuf avertissements de noms de binders
inutilisés dans le type quantifié de l'induction ; rendre anonymes
ces binders sans supprimer les prémisses, corps inchangé. Correctif
180b groupé avec 181 ; validation sans avertissement à confirmer.
