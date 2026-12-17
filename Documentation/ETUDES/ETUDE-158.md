# Étude 158 — IX.G.7 : réindexation des sommets et présentation rectangulaire

## Réindexation bijective des sommets
Pour e:U≃V, on conserve les indices d'arêtes et transporte leurs extrémités par e⁻¹. L'incidence réindexée a pour entrée A(e(u),i) ; le laplacien a pour entrée L(e(u),e(v)). La bijection e se restreint aux sommets hors du sol et réindexe également le vecteur source entier : la coordonnée vaut 1 exactement au pôle source. L'équivalence du conoyau de 150a transporte donc les classes des sources sans signe supplémentaire ; par 155b elle induit une équivalence des quotients polaires.

## Présentation rectangulaire du quotient
Pour une matrice carrée entière A et une coordonnée a, soit π la projection qui supprime cette coordonnée du vecteur cible. Elle est surjective, par prolongement nul en a, et son noyau est le sous-module engendré par le vecteur de base δ_a. Soit A' la matrice obtenue en supprimant seulement la ligne a. Alors π(Az)=A'z pour tout z. Le noyau de la surjection z ↦ [π(z)] dans coker A' est exactement im A + ℤδ_a : si π(z)=A'w, alors z−Aw est dans ker π ; la réciproque est immédiate. Le premier théorème d'isomorphisme et le troisième théorème déjà utilisé en 151a donnent
coker A / <[δ_a]> ≃ coker A'.
Aucune hypothèse de rang ou de non-singularité n'est requise. Une seule coordonnée ou aucun indice restant dans la cible est admis.

Pour le laplacien ancré en b et a≠b, la source ancrée est précisément δ_a. D'où Q(G;a,b) présenté par les lignes du laplacien hors de a,b et les colonnes hors de b. Il ne faut pas confondre ce conoyau avec celui de la sous-matrice principale à deux pôles. Cette formulation permet des calculs directs des facteurs invariants par une forme normale de Smith rectangulaire ; une API générale de certificats rectangulaires et l'extension à toutes les présentations intrinsèquement admissibles ne sont pas établies ici.

## Livraison
3 modules, 18 noms historiques. Réindexation indépendante de la branche rectangulaire. Aucun changement de configuration ni des certificats validés ; pas de nouvelle attribution bibliographique, démonstrations directes par réemploi des résultats 150a,151a,154,155b. Après validation, établir le bilan IX.G puis engager IX.H selon l'accord.

## Retour 158 et correction 158a
Les trois modules compilent, 2792 noms audités avec les axiomes usuels, 4487 constantes distinctes, 0 anomalie et divergence. Rapport temp/controle134-qclgtg8t non promu pour deux avertissements de variables de section inutilisées. Retrait explicite des instances DecidableEq superflues dans les lemmes de réindexation du laplacien réduit et de commutation de la projection avec le produit matrice-vecteur. Aucun changement de preuve, de configuration ni de nombre de noms. Contrôle global direct conformément à 116/125.

## Validation 158a
158a : build global 3125 jobs, 268 modules, 2792 noms historiques audités, axiomes usuels uniquement, zéro avertissement, anomalie ou divergence ; 4487 constantes distinctes, 4512 occurrences, 569 imports, 25 redondances, 16 origines multiples, 1 origine externe et 1 différence de corps signalée (nombres inchangés depuis 154). Rapport promu temp/controle134-3hw88hto, sources d952be5d859ba5f0c7f79ac497649c1bb1c58e9b695fbc95b13bb4c7b5d86a93.
