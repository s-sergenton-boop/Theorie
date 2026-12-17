# Étude 143 — VIII.4, cartes combinatoires et reconstructions canoniques (validé en 143a)

## Mission et sources
VIII approuvée en 139, états 140c, 141d, 142b validés. P et VI distinguent déjà cartes, dessin planaire et dualité algébrique. Lecture ciblée de MathWorld « Rotation System » (définition et principe de rotation), rappel ETUDE-119 et lecture antérieure de Tutte 1979. Code exact Mathlib Cycle.Basic au commit 0df444a360eaa60ab8c11dca51a86af692955474, lignes 43–191 : SameCycle, puissances, existence de puissance naturelle pour un type fini. Pas de nouvelle dépendance. Convention conservée : α retourne la demi-arête, φ=σ∘α, origine du dart false = tail.

## Énoncés et preuves mathématiques avant formalisation
1. Pour permutation s d’un type fini A et labels f:A→B, un certificat fournit rep:B→A et dist:A→Nat. Conditions : f∘s=f, f(rep(b))=b, s^dist(a)(rep(f(a)))=a. La seconde assure la surjectivité. Même label implique même cycle en passant par le représentant ; même cycle implique même label par invariance et existence d’une puissance naturelle. Réciproque : choisir un représentant par surjectivité et une distance par appartenance au même cycle. Pas d’hypothèse de non-vacuité cachée : si A est vide, seul B vide admet ce certificat.
2. Pour une carte réalisant G et dont la duale réalise D, les labels du successeur σ(d) sont (G.orig(d), D.orig(α(d))). Si le couple (G.orig(d),D.orig(d)) identifie au plus une demi-arête, deux rotations avec les mêmes labels exacts coïncident point par point. La condition d’injectivité n’est pas supposée pour toutes les cartes. Aucune classification modulo isomorphisme ni normalisation globale n'en découle.
3. Pour chaque exemple, reprendre les réseaux complétés déjà validés. Les indices d’arêtes originales et none sont inchangés. Pour chaque dart, rechercher le successeur par les deux labels ; il existe exactement un candidat dans les deux exemples. Certifier l’inverse, la constance des labels, les représentants et les distances jusqu’aux darts. Un décodeur avec valeurs arbitraires hors image certifie l’injectivité sur les darts réels. Euler et connexité proviennent des théorèmes généraux. La carte ainsi obtenue est unique **à ces réseaux orientés et labels fixés**, non comme carte de tout pavage équivalent. On ne prétend pas qu’un dessin géométrique donné induit cette rotation.
4. Équivalences des quotients canoniques vers les labels. Elles préservent les extrémités, y compris les quatre pôles, les courants et les énergies. Après retrait de none, tirer en arrière les potentiels géométriques connus. Tous les courants sont non nuls ; employer allActiveEquiv. Appliquer reconstructedTiling à la paire canonique et à la dualité des complétions donnée par la carte. Les coordonnées coïncident avec la reconstruction déjà validée, donc avec chaque pièce initiale. Perfection, primitivité, simplicité transférées. Ne pas confondre avec l’existence normalisée à partir des seules données d’une carte quelconque ni avec une récupération générale des réseaux.
5. Témoin négatif : trois arêtes parallèles orientées de 0 à 1. Cycles de rotation aux deux sommets dans le même ordre → une face, Euler 0 ; ordre contraire → trois faces, Euler 2. Deux cartes connexes, même réseau primal étiqueté, dualité d’incidence pour Euler 2 mais pas pour Euler 0. Cela met en évidence la nécessité de l’information de rotation et de la condition d’Euler. Aucune assertion sur une réalisation sur une surface n’est ajoutée.

## Calculs indépendants
Numéro de dart = 2e + b, b=0 false, b=1 true, e=n représente none. Les listes sont des cycles, pas les indices de sommets. Les calculs ont été faits en Python en arithmétique exacte à partir des sources Example*Networks et orientations de complétion.

### 32x33
- σ : [[0, 9, 11, 4], [1, 3, 19], [2, 5, 7], [6, 13, 15], [8, 18, 14, 16], [10, 17, 12]]
- φ : [[0, 3, 5], [1, 9, 18], [2, 19, 14, 6], [4, 7, 13, 10], [8, 11, 17], [12, 15, 16]]
- 6 sommets, 6 faces, 10 arêtes, Euler 2. Les 20 couples de labels sont distincts.

### 112x112
- σ : [[0, 42, 4, 2], [1, 11, 26, 24, 22, 20], [3, 7, 14, 12, 10], [5, 8, 6], [9, 18, 16, 15], [13, 17, 30, 28, 27], [19, 34, 31], [21, 37, 40], [23, 33, 38, 36], [25, 29, 32], [35, 43, 41, 39]]
- φ : [[0, 11, 3], [1, 42, 41, 21], [2, 7, 5], [4, 8, 18, 34, 43], [6, 14, 9], [10, 26, 13], [12, 17, 15], [16, 30, 19], [20, 37, 23], [22, 33, 25], [24, 29, 27], [28, 32, 38, 35, 31], [36, 40, 39]]
- 11 sommets, 13 faces, 22 arêtes, Euler 2. Les 44 couples de labels sont distincts.

## Livraison candidate
- `Reseaux/OrbitCertificates.lean` : 7 noms.
- `Reseaux/RotationPairCertificates.lean` : 4 noms.
- `Pavages/MarkedMapPresentation.lean` : 15 noms.
- `Pavages/Example32x33Map.lean` : 27 noms.
- `Pavages/Example32x33MapReconstruction.lean` : 19 noms.
- `Pavages/Example112x112Map.lean` : 27 noms.
- `Pavages/Example112x112MapReconstruction.lean` : 19 noms.
- `Reseaux/ParallelMapExamples.lean` : 49 noms.
Total 167 noms sélectionnés ; 8 modules nouveaux. Les preuves Lean ne sont pas compilées dans l’environnement de rédaction. Compilation séquentielle des branches indépendantes ; audit consolidé unique après succès. Pas de changement de version, dépendance, convention, outil ou règle.

## Retour 143 et correction 143a
Installation conforme ; MarkedMapPresentation et OrbitCertificates compilés sans avertissement signalé (22 noms sélectionnés). RotationPairCertificates : un échec à la seconde projection de successor_labels ; le type après simplification de l’hypothèse est déjà l’égalité voulue sur D.dartOrigin, mais le but conserve (pairedOrigin ...).2. Exposer définitionnellement le but avec change avant simpa. Aucun changement de définition ni d’énoncé. Relecture des modules différés : deux copies excédentaires identiques de mapReconstructed_simple dans chacun des deux fichiers Example*MapReconstruction, erreur de préparation du lot non encore rencontrée par le compilateur. Supprimer ces quatre copies, conserver un exemplaire de chaque théorème et toutes les directives d’audit. Ne pas confondre ces doublons textuels avec les origines multiples de constantes générées par Lean. Reprendre les six cibles non compilées selon les dépendances ; contrôle consolidé unique après réussite. 142b reste l’état globalement validé.

## Validation 143a
143a validé : 202 modules (123 Pavages, 77 Reseaux, 2 Topologie), 2321 noms historiques, 3673 constantes distinctes, 3688 occurrences, 401 imports, 20 redondances structurelles, zéro avertissement, anomalie ou divergence ; huit origines multiples, aucun corps différent signalé. Rapport promu `temp/controle134-t5twyryh`, build global 3049 jobs. Sources SHA-256 `5ad0095bbef42be1f23a3c0ab407945f60e73a0692da7838760f2231f4ee211a`. Technique et outils inchangés. VIII.4 validée dans son périmètre, pas de réalisation topologique ou normalisation générale.
