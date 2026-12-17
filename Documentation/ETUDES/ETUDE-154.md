# Étude 154 — IX.G.1 : classes d'arêtes et nouvelle orientation

## Accord et programme
Après la clôture 153, T15 et T16 approuvés comme objectifs à long terme, voir THEOREMES. IX.G approuvée immédiatement, puis IX.H. Références proposées B25–B30, B08 déjà présente. Aucun résultat de la littérature supplémentaire présumé ; lire les textes ciblés lors des étapes correspondantes.

IX.G : (1) quotient des arêtes et classe d'une arête ; (2) groupes critiques marqués par élément et sous-groupe ; (3) dualité polaire, respect à un signe près ; (4) quotient polaire commun aux réseaux originaux ; (5) exemples certifiés ; (6) invariances par réorientation, réindexation et ancrage dans leurs périmètres justifiés. La preuve candidate de l'utilisateur s'appuie sur le quotient de 152d, où la classe du vecteur d'arête polaire devient ±p dans le groupe complété. Une identification signée doit échanger les réseaux entiers de cycles/coupures et envoyer le vecteur polaire sur ± le vecteur polaire opposé. En quotientant encore par le sous-module engendré par ce vecteur, puis en composant avec les équivalences de 151a, on obtient le quotient commun. D'abord le cas Option E partagé ; généralisation signée après transport explicite. Indépendance vis-à-vis de toute présentation non présumée.

IX.H (approuvée après IX.G) : rang et indépendance, suppression/contraction (boucles/parallèles et arête distinguée), polynôme de Tutte, récurrence suppression-contraction, dualité du polynôme, spécialisations électriques et polaires, exemples. Pour deux pôles distincts d'un réseau connexe, la suppression de l'arête polaire ajoutée retrouve le réseau original ; la contraction identifie les pôles. À établir formellement : T(1,1) compte les arbres sur ces réseaux connexes, et la contraction correspond exactement aux forêts à deux racines. Alors le quotient est la conductance, avec dénominateur non nul. Aucun théorème de Tutte n'est déclaré acquis à cette étape.

## Preuve mathématique de IX.G.1
La preuve de 152d compose deux transports de quotients le long d'égalités de sous-modules et l'équivalence du premier théorème d'isomorphisme. Le premier transport et le dernier conservent les représentants ; l'étape centrale induit le produit par l'incidence ancrée A. Pour un vecteur x, l'image de sa classe est donc la classe de Ax dans le conoyau du laplacien réduit. Pour le vecteur unité de l'arête e, Aε_e est la colonne e, soit la différence des sources ancrées de ses extrémités (la source située au sol vaut zéro). La classe d'une arête orientée de a vers b, b étant le sol, devient exactement p ; dans le sens opposé elle devient −p. Cela inclut les boucles (différence nulle). Les résultats de 151a et 152d sont réemployés sans redéfinir leurs équivalences.

## Livraison candidate
Un module, sept noms audités ; 254 modules et 2729 noms historiques. Pas de Lean local ; syntaxe du script et empreintes vérifiées. Contrôle consolidé après compilation ciblée.

## Validation 154
154 : build global 3111 jobs, 254 modules, 2729 noms historiques, 4333 constantes distinctes, 4357 occurrences, 533 imports, 25 redondances, zéro avertissement, anomalie ou divergence, axiomes usuels. 16 origines multiples, 1 origine externe, 1 différence de corps ; rapport promu temp/controle134-i60_2ns7, sources c1756ffb538abcf932b6d6ea47c88c660c617b3b690585e0795f0f6493151a24.
L’origine externe nouvelle est un signal de provenance, non une anomalie d’audit ; son identité reste à examiner. Diagnostic ciblé en 155.
