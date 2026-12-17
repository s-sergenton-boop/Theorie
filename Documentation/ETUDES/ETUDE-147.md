# Étude 147 — IX.E.2 : dénominateurs et système polaire entier

## Retour 146
Les trois modules compilent ; build global 3063 jobs, audit 2554 noms sains, inspection 4016 noms distincts (4037 occurrences), 216 modules et 445 imports, zéro anomalie/divergence. Rapport non promu uniquement pour quatre avertissements de variables de section inutilisées dans ElectricalArithmetic : treeForestFactor_dvd_tree, treeForestFactor_dvd_forest, treeForestFactor_symm, treeForestFactor_eq_of_coprime_counts. Correction regroupée avec le développement suivant : omit [Fintype V] in, généralisation des hypothèses sans désactivation de linter. Le journal filtré ne donnait pas la liste des variables ; Fintype V est déduit de la définition des comptages, à confirmer en compilation. Retour 146 : 14 origines multiples et une différence de corps ; rapport de référence 144a inchangé tant que 147 n'est pas consolidé. Règles 116/125, quota déclaré 75 %.

## Mathématiques
Reprendre les preuves et sources de l'étude 146, notamment Stanley §3, th. 3.1 (conoyau du laplacien réduit). Ce lot établit le lien avec le système entier avant l'implantation du groupe quotient. Pas de nouvelle affirmation sur la littérature ni sur les API de Smith.

Un multiplicateur naturel D efface les dénominateurs d'une famille réelle lorsque chaque produit D*x est entier. Si un potentiel est nul en b et tous les sommets atteignent b, alors D efface les dénominateurs des potentiels si et seulement si ceux des courants : le sens direct est la différence de deux entiers (DeterminantDirichlet), le sens inverse s'obtient en remontant un chemin non orienté depuis b, par additions ou soustractions de courants entiers. Ce lemme ne nécessite ni finitude, ni harmonicité. Pour un pavage primitif, les courants de p sont les côtés naturels de PGCD 1 ; pour tout d>0 naturel, les courants de p/d ont multiplicateurs exactement les multiples de d, par 146. Donc il en est de même des potentiels p/d, si p est ancré en zéro et la connexité requise est satisfaite.

Le potentiel de tension unitaire est p/H ; celui de courant unitaire est p/W (flux supérieur W, divergence nulle hors des pôles). Dénominations exactes : leurs multiplicateurs naturels sont respectivement les multiples de la hauteur et de la largeur primitives, y compris 0. Le plus petit positif est donc H ou W respectivement. Unicité de la tension par Dirichlet à deux pôles ; du courant par Dirichlet au seul pôle inférieur (source imposée à tous les sommets hors sol). Le courant unitaire est la solution de tension unitaire divisée par la conductance, strictement positive lorsque les pôles sont reliés. Sa valeur supérieure est la résistance effective.

Soit A entière carrée, b entière, x solution réelle de A x=b, A injective sur les vecteurs réels. D*x est entier ssi il existe z entier tel que A z=D*b : sens direct par linéarité et injectivité de la coercition Z vers R ; sens inverse par unicité réelle de la solution de A y=D*b. Aucun choix de base de Smith requis.

Dans un réseau ancré en b, la restriction du potentiel de courant unitaire à V privé de b satisfait L_b x=e_a. L_b est injective sur R par accessibilité au sol. L'identité précédente donne l'équivalence entre multiplicateur du potentiel et appartenance de D*e_a à l'image de L_b sur Z. L'adjugée fournit aussi le multiplicateur τ pour le potentiel de courant unitaire, avec ou sans hypothèse de connexité pour cette seule identité. Application au réseau de niveaux et de composantes d'un pavage primitif : D*e_a est dans l'image entière exactement lorsque w divise D. Aucune hypothèse de perfection, simplicité, ni réalisation plane.

## Suite
L'ordre de la classe polaire dans le futur conoyau est donc préparé par une caractérisation exacte de ses multiples nuls : w, pour le réseau horizontal original, h par transposition. Le groupe quotient, sa finitude/cardinalité, Smith et le quotient par la classe polaire restent à formaliser. Ne pas confondre réduction à un pôle (arbres) et réduction aux deux (forêts) ni le groupe original avec la complétion.

## Retour 147 et correction 147a
ElectricalArithmetic et ses deux utilisateurs 146 compilent sans avertissement : les quatre hypothèses Fintype V inutilisées ont bien été éliminées. PotentialDenominators : un échec de réécriture sur le potentiel local u, l'hypothèse hu portant sur son expression développée. Donner explicitement à hu le type G.IsUnitPotential a b u, ce qui aligne les réécritures au pôle inférieur et hors des pôles. Aucun changement de définition, d'énoncé ou d'autre module. GroundedIntegerSystems et PrimitivePotentialDenominators différés ; reprendre les trois cibles restantes et contrôle consolidé unique après succès. Quota communiqué 70 %.

## Retour 147a et correction 147b
PotentialDenominators compile sans avertissement. GroundedIntegerSystems : absence de DecidableEq ι dans le système générique, nécessaire pour mapMatrix ; les autres diagnostics découlent du théorème non élaboré. Ajouter l'instance explicite, disponible pour le sous-type des sommets hors sol. Aucun changement de formule. Reprendre GroundedIntegerSystems et son dépendant, puis contrôle global si succès.

## Livraison candidate
3 modules nouveaux, 31 noms ; correction des quatre avertissements 146 ; total 219 modules/2585 noms. Recompiler ElectricalArithmetic et ses deux utilisateurs 146, puis les branches de 147 en respectant les dépendances. Contrôle consolidé unique après succès. Pas de Lean local, pas de changement de dépendances.

## Validation 147b
147b : compilation ciblée et globale (3066 jobs), audit des 2585 noms, aucun avertissement, anomalie ou divergence ; 219 modules, 4050 constantes distinctes, 4071 occurrences, 451 imports, 25 redondances, 14 origines multiples et une différence de corps signalée (nombre inchangé). Rapport temp/controle134-j_p377d3, sources ff1b16dc4658ff3cf86392f054666a098364de1768c1a7731813e3e07f61810b.
