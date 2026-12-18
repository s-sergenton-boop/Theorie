# Lot 182 — IX.I : compléments de clôture et certifications élémentaires

## Retour 181a
PerfectionCurrentInterface : 2200 jobs, 6,8 s, deux déclarations
validées ciblées, axiomes usuels, aucun avertissement rapporté.
PerfectionArithmetic : une seule erreur ligne 84, l'égalité
des côtés est encore une application lambda après introduction.
181b explicite cette égalité par change avant rw, sans changer
l'énoncé. Le build cible et l'audit global ont été différés.

## Réexamen des objectifs approuvés (étude 170)
IX.I.1 : 171a/172b établissent coefficients rationnels/réels,
transpedances, indépendance du sol, réciprocité, composition,
diagonales/résistances et forme positive sur sources équilibrées.
IX.I.2 : 172b/173a/174b établissent Woodbury, Sherman–Morrison,
déterminant, adjonction/suppression, contraction et identification ;
le complément de Schur existant est réutilisé. Pas de formule
d'inverse de suppression singulière et pas de contraction d'une
boucle par la formule à dénominateur nul.
IX.I.3 : 174a/175 : normalisation primitive, dénominateur exact,
ordre/index polaires et dimensions. Le PGCD normalisé égal à 1
ne donnait pas encore une déclaration explicite d'unicité de la
normalisation ; ajout du lemme par Finset.gcd_mul_left. L'interface
au réseau de niveaux était validée ; l'interface générique à toute
présentation compatible est obtenue de PrimitivePolarIndex et
de l'identification réduction/index, sans reconstruire ce résultat.
IX.I.4 : 176–180b : 6.12–6.15, 6.11 qualifié, 6.17, 6.16,
6.20, 6.21 qualifié. 181a/181b : passage à la perfection géométrique.
Les hypothèses de non-trivialité et de non-nullité sont maintenues.
La clôture n'est pas motivée par le quota ou la demande de pause.

## Tests exacts annoncés dans l'étude 170
Les résultats généraux doivent être confrontés aux cas élémentaires.
Réutiliser les réseaux et comptages historiques ElementaryTwoPole et
ElementarySeries au commit 169 :
- Deux indices parallèles opposés et une boucle : J=(1,-1,0),
  transfert diagonal 1/2, transpedance 1 après changement de sol.
  Suppression de la boucle : nombre d'arbres inchangé (2).
  Identification des pôles : transfert nul.
- Chemin de deux arêtes : chaque suppression déconnecte (nombre
  d'arbres zéro), chaque courant complet est 1. La complétion est
  le triangle de complexité première 3. Le chemin est irréductible
  mais ses deux courants égaux correspondent à une coupure triviale
  isolant le sommet intermédiaire. C'est l'objection exacte à
  l'interprétation non qualifiée de 6.21 ; ne pas assimiler prime
  à parfait. Ces tests sont des conséquences de la théorie générale,
  non un fondement de conjectures ni une énumération de pavages.

Deux déclarations de compléments (ReductionNormalization,
PrimitiveReductionCompatible) et sept certificats nommés dans
TransferRegression, qui utilise decide du noyau et aucun native_decide.
Aucune extension autonome du programme. Sources effectivement lues :
étude 170, registres et fichiers Lean des lots 171–181a ;
PrimitivePolarIndex, ElementaryTwoPole, ElementarySeries au commit 169.
Aucun nouvel accès à un document scientifique non requis ; B02 reste
la source des résultats, étude 170 des objectifs approuvés.
Correctif 181b groupé. Audit global uniquement si toutes les validations
ciblées réussissent sans avertissement. Pause après clôture documentaire.

## Retour 182 et correctif 182a
PerfectionArithmetic (2653 jobs) : 3 déclarations validées ciblées ;
PrimitiveReductionCompatible (2630 jobs) : 1 déclaration validée
ciblée. Axiomes usuels, aucun avertissement rapporté.
ReductionNormalization : reste normalize m = m sur ℕ après
gcd_mul_left ; simplification finale. TransferRegression : les
notations locales M et P ne sont pas reconnues devant les
projections Lean ; écrire directement mixedNetwork et
(seriesNetwork (Fin 1) (Fin 1)). Expliciter les cas finis pour le
pont et les deux pôles de la coupure. Énoncés mathématiques
inchangés, sauf développement définitionnel des notations.
Les deux modules validés ne font pas l'objet d'un nouveau build
ciblé. Audit global seulement après validation des deux correctifs.

## Retour 182a et correctif 182b
ReductionNormalization : build (2180 jobs), axiomes usuels, mais
avertissement unnecessarySeqFocus. Remplacer la composition <;>
par deux tactiques successives, sans désactiver le linter.
TransferRegression : les projections sont reconnues ; trois buts
élémentaires restent ouverts (opposé du cast naturel de 1,
valeur au sommet 2 de seriesVoltage, inégalité 2 ≠ 1 dans Fin 3).
Les corriger par norm_num, les deux inégalités décidables explicitement,
et decide. Corriger les trois avertissements unnecessarySeqFocus.
Aucun changement des énoncés ; audit global toujours différé.

## Retour 182b et correctif 182c
ReductionNormalization : 2180 jobs, 1,2 s, une déclaration
validée sans avertissement. TransferRegression : 2202 jobs, 1,5 s,
sept déclarations compilées, axiomes usuels ; aucun échec de preuve.
Trois avertissements sur deux lignes du certificat triangle :
decide superflu après le calcul du nombre d'arbres et composition
<;> inutile après le calcul du PGCD. Retrait du premier et
tactiques successives pour le second. Aucun énoncé modifié.
Ne relancer que TransferRegression puis audit global si conforme.

## Validation 182c
TransferRegression : 2202 jobs, 6,9 s, sept déclarations validées sans
avertissement, axiomes usuels. Verifier.sh --audit : build 3173 jobs,
LAKE_BUILD=OK (3 s), AUDIT=OK 3161 déclarations, 311 modules.
Journal temp/theorie-182c-audit-global.9DHAhGAM.log.
Contrôle consolidé ultérieur : temp/controle134-966pgnbx/rapport.json ; voir BILAN-183.
Aucun correctif scientifique supplémentaire ; clôture documentaire 183.

Le premier contrôle consolidé 183 a été interrompu par le verrou
historique de 161 ; il ne s'agit pas d'un échec Lean. L'actualisation
183a approuvée et documentée permet de conserver toutes les
vérifications, voir BILAN-183.
