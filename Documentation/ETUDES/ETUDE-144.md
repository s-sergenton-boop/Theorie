# Étude 144 — VIII.5 : famille large (validée en 144a)

## Sources et intention
B02, §9.2, pp. 334–335, figure 12 et (9.21)–(9.26), pages originales relues. Voir ETUDE-128 et les modules WideRectangle*. L’indice de B02 est n+1 pour notre n. Le signe du terme en φ précédent dans le côté inférieur doit être cohérent avec b_r=q−a_r ; précaution déjà prise à l’étude 128, pas de correction de la famille existante. Réutiliser les définitions validées, les certificats naturels de simplicité, LevelPresentation, IntegerCertificates et eval_det. Pas de définition fondamentale nouvelle.

## Résultats cibles et preuves mathématiques
La famille a 3n+4 pièces ; pour n≥2 perfection déjà démontrée ; n=0,1 exclus par ordre minimal neuf. Intégralité des côtés déjà acquise, implique celle du pavage. Conductance W/H et résistance H/W, énergie WH par théorèmes généraux. Pour n>0 le premier connecteur a côté 3 : PGCD des côtés divise 3, donc vaut 1 ou 3. Le côté de jonction J=A−B est une pièce. Si 3 ne divise pas J, le PGCD vaut 1. Réciproquement, si 3 divise J, H=5A+B est multiple de 3, 2b_i=H−3(A_i−B_i) implique 3|b_i et les autres côtés sont multiples de 3 par les formules existantes. La matrice de récurrence (A,B)→(4A−B,A) a pour cube [[56,−15],[15,−4]], donc J_(n+3)=−J_n+3(14A_n−4B_n). Divisibilité par 3 périodique ; trois valeurs initiales montrent qu’elle équivaut à n%3=1. Ainsi, pour n>0, primitivité ssi n%3≠1. Le résultat porte sur les côtés, non le PGCD des dimensions.

Présentation horizontale pour n≥2 : 3 labels spéciaux (bas, haut, dernier bas), n+1 hauteurs de l’escalier. Les inégalités de la famille large distinguent ces hauteurs ; les extrémités suivent les formules de chaque type de pièce. LevelPresentation donne l’équivalence avec les niveaux, donc n+4 sommets. Pas d’identification des composantes géométriques.

## Exemples exacts
n=2 : 130×79, 10 pièces, PGCD 1 ; n=4 : 2913×1101, 16 pièces, PGCD 3. Les données naturelles sont certifiées et liées à wideTiling par réindexation, pièce par pièce. Test de coins exact : aucun sous-rectangle propre de plusieurs pièces pour les deux exemples (calcul indépendant Python). Invariance de simplicité par réindexation via le critère de coins. Les deux pavages sont simples et parfaits ; le second non primitif. Aucune généralisation de leur simplicité n’est proposée.

Pour le 130×79 : 6 sommets horizontaux, 7 verticaux, 10 arêtes. C_h=130/79, C_v=79/130, R inverses, énergie 10270. Arbres/forêts h=(130,79), v=(79,130) ; complétions 209 arbres chacune. Orthogonalité entière des incidences complétées et relation 6+7=11+2. Vérifications indépendantes en arithmétique exacte (matrices, mineurs, incidence, coordonnées, disjonction et recouvrement par aire). Le candidat transporte ces calculs vers Lean, reconstruit les pièces et leur simplicité. Pas d’étude électrique complète du cas n=4, pas de carte ou de présentation verticale générale, pas de normalisation.

## Correction 144a
Compilation 144 rapportée : neuf cibles sur onze réussies. Dans WideRectangleLevels, expliciter le cardinal de la somme des deux types finis avant omega et retirer le change inutile ; dans WideExample2Reconstruction, prendre le véritable pôle vertical 6 (et non 5) dans la preuve de connexité de la complétion. Les énoncés, définitions et autres modules restent inchangés. Recompiler ces deux cibles, puis contrôle consolidé si succès.

## Validation
Candidat 144, 11 modules, 200 noms sélectionnés ; 143a reste validé. Les contrôles statiques et calculs indépendants ne remplacent pas la compilation et l’audit dans l’environnement verrouillé. Compiler les branches indépendantes selon 116 ; avertissements selon 125. Après validation, bilan VIII ; aucune orientation suivante engagée.

## Retour 144a
Toutes les cibles et le contrôle consolidé réussis, 2521 noms historiques, 3972 constantes distinctes, zéro avertissement, anomalie ou divergence. Rapport temp/controle134-34v7fns7. Voir le [bilan 145](../BILANS/BILAN-145.md) pour le traitement de widePair.eq_def.
