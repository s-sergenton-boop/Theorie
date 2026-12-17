# Étude 152 — IX.E.7 : réseaux entiers et dualité des groupes critiques

## Réseaux de cycles et de coupures
Soit B l'incidence entière. C = ker B et D = im Bᵀ sont des sous-modules de Z^E. Si le réseau est connexe, une coupure réelle entière sur chaque arête est la coupure d'un potentiel entier : soustraire la valeur au sol, puis propager l'intégralité le long des chemins, par le résultat de 147b avec multiplicateur 1. La dualité d'incidence de VIII échange les sous-espaces réels. Avec la saturation précédente et l'orthogonalité entière, elle échange donc aussi C et D exactement sur Z.

## Présentation du groupe critique
Retirer la ligne du sol b dans B donne A. Chaque chemin de v vers b porte le flot signé entier de divergence δ_v−δ_b ; la restriction au complément du sol donne δ_v. Ces vecteurs engendrent le module entier des sommets non ancrés, donc A est surjective. La somme des lignes de B est nulle : ker A = ker B. L'image de Aᵀ est l'image de Bᵀ : prolonger par zéro ou soustraire la valeur au sol.
Pour toute matrice entière A, A⁻¹(im AAᵀ) = ker A + im Aᵀ : Az = AAᵀ x équivaut à z−Aᵀx ∈ ker A. Lorsque A est surjective, le premier théorème d'isomorphisme donne Z^E/(ker A + im Aᵀ) ≃ Z^I/im AAᵀ. Le Gram est le laplacien réduit. L'équivalence du quotient entier des arêtes au groupe critique prouve l'indépendance du sol et, par échange de C et D, l'équivalence Z-linéaire des groupes critiques des réseaux incidence-duaux. Boucles et parallèles restent admises.

## Exemples et limites
Les trois paires de réseaux complétés dont la dualité est déjà certifiée (32×33,112×112,130×79) reçoivent une équivalence explicite au sens des types Lean. Pas d'affirmation analogue pour les réseaux non complétés ; pas de correspondance des classes polaires ni de forme de Smith des complétions déduite sans preuve supplémentaire. Les équivalences sont non calculables en Lean, à distinguer d'un certificat matriciel numérique.

## Retour 152 et correction 152a
IncidenceCokernel compile sans avertissement. Deux définitions de sous-modules dans IntegerIncidenceLattices doivent être marquées noncomputable, car l'incidence existante l'est. Aucune modification des énoncés. Reprendre cette cible et les trois descendants ; conserver IncidenceCokernel compilé. Quota communiqué : 31 %.

## Retour 152a et correction 152b
IntegerIncidenceLattices compile sans avertissement : échange intégral des deux réseaux acquis. GroundedIncidenceLattices : corriger la position de omit, comparer les colonnes par cas pour les instances de décidabilité, traiter le vecteur nul point par point, typer Pi.single et isoler le terme diagonal de la somme. Retirer les deux causes d'avertissement. Reprendre cette cible et les deux descendants. Quota communiqué : 30 %.

## Retour 152b et correction 152c
Les corrections précédentes éliminent les erreurs de colonnes, de flot nul et de sommation. Le seul échec restant concerne la réduction de l'application de la fonction source : utiliser simp only à la place de rw (réduction bêta avant simplification de l'indicatrice). Omettre aussi Fintype E dans l'égalité d'images transposées. Quota communiqué : 29 %.

## Retour 152c et correction 152d
Les cinq modules compilent ; audit des 2722 noms avec axiomes usuels, 0 anomalie et divergence, 4320 constantes distinctes. Le rapport temp/controle134-8x2bqxgn reste non promu par un unique avertissement : Pi.single_apply est redondant dans simp [Pi.single_apply, Ne.symm h] (colonne 12). Retirer cet argument, sans modification mathématique, et relancer directement le contrôle global. Quota communiqué : 28 %.

## Livraison candidate
5 nouveaux modules et 20 noms. Deux branches de preuve indépendantes, contrôle consolidé unique après réussite. Pas de modification des certificats numériques, ni de la technique ou des outils. Pas de Lean local.

## Validation 152d
152d : build global 3110 jobs, 253 modules, 2722 noms historiques audités, axiomes usuels uniquement, zéro avertissement, anomalie ou divergence ; 4320 constantes distinctes, 4343 occurrences, 532 imports, 25 redondances, 15 origines multiples et une différence de corps signalée (nombre inchangé). Rapport promu temp/controle134-un6d4_dq, sources d0b9ce06227b955011b8c0b3422e5fe6831f6b0f1197f00cf79221afc5e83da1.
