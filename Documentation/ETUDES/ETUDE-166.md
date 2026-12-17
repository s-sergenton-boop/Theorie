# Étude 166 — Polynôme de Tutte et suppression-contraction (IX.H.3–4)

## Cadre
Suite du plan IX.H et des preuves de rang validées jusqu’à 165d. Preuve directe par les parties ; pas de nouvelle lecture intégrale revendiquée, voir références et étude 163. Pas de passage au graphe simple : boucles, arêtes parallèles et sommets isolés sont autorisés.

## Preuves préparatoires
1. Pour S fini, définir R_G(S;u,v)=Σ_{A⊆S} u^(r(S)−r(A)) v^(|A|−r(A)). Les exposants sont non négatifs par monotonie et borne du rang. Tutte T=R(x−1,y−1) dans l’anneau des polynômes à deux variables à coefficients entiers. R(0,0) compte les bases puisque exactement les parties dont les deux exposants sont nuls contribuent 1 (0^0=1). Sous connexité, IX.H.2 identifie ces bases aux arbres couvrants. R(1,1)=2^|S|. Ces deux identités donnent T(1,1) et T(2,2).
2. Pour e∉S, les parties de S∪{e} se partitionnent entre A⊆S et A∪{e}, A⊆S, avec bijection par insertion. Le premier groupe apporte u^(r(S∪{e})−r(S)) R_G(S). Le second, par r_C(A)+r({e})=r(A∪{e}), apporte v^(1−r({e})) R_C(S). Ici C=contractNetwork e conserve les labels, mais les parties ne contiennent jamais e.
3. Si e est une boucle, son insertion ne change aucun rang et la contraction ne change pas les rangs : facteur 1+v. Si e est un coloop dans S∪{e}, r(S∪{e})=r(S)+1 et r({e})=1. Par monotonie de la neutralité, aucune partie de S ne peut être neutre à l’insertion ; les rangs contractés sur S coïncident donc avec ceux du réseau initial : facteur 1+u. Si e n’est ni boucle ni coloop, les deux puissances supplémentaires sont nulles : somme des deux mineurs. Après translation, facteurs y et x.
4. Subsets des indices de subtype S : bijection par image de Subtype.val, inverse par filtrage de univ selon l’appartenance à la partie. Cardinal et rang conservés par 165d. Cela transporte les formules aux véritables mineurs deleteEdge et contractEdge sur univ.erase e. Un pont est précisément une arête dont les extrémités ne sont plus reliées après suppression ; son rang singleton vaut 1.

## Limites
Les théorèmes de dualité, les forêts polaires et conductances, ainsi que l’identification éventuelle à des abstractions matroïdales plus générales, demeurent à traiter. Les spécialisations sont établies par la formule dans tout anneau commutatif, sans encore décrire les coefficients ou le morphisme universel d’évaluation. Preuves Lean candidates : compilation et audit nécessaires. Lot groupé IX.H.3–4, avec une première spécialisation de IX.H.6.

## Correction 166a
166 : GraphicTutte et TutteDeletionContraction compilés ; avertissement de variable de section DecidableEq E inutilisée, et échec d’inférence de la fonction de somme dans TutteMinors. Retrait de l’hypothèse inutile de la section des spécialisations, réintroduction pour les arbres ; passage explicite de la fonction sommée. Les identités mathématiques ne changent pas. Compilation des dépendants et audit groupés.

## Validation 166a
166a : 282 modules, 2907 noms historiques audités, 4665 constantes distinctes, 4690 occurrences, 591 imports, 25 redondances, zéro avertissement, anomalie ou divergence. Rapport promu temp/controle134-p1g6jam0. Les trois modules du polynôme de Tutte et des lois de suppression-contraction sont validés.
