# Étude 163 — IX.H.1 : rang graphique et indépendance

## Cadre
IX.H approuvée après IX.E ; IX.G clôturée en 159. Lecture ciblée B25, Oxley, Matroid Theory (2011), §1.1 pp. 11–12 : matroïde graphique sur les arêtes, forêts, boucles et parallèles. §1.3 p. 21 : caractère sous-modulaire du rang, caractérisation du rang d'un matroïde. La bibliothèque conserve les sommets isolés et les indices des arêtes. Une restriction ne doit pas être confondue avec un sous-graphe induit par les sommets.

## Démonstrations préparatoires
Pour S⊆E, définir r(S) comme le rang des colonnes de l'incidence rationnelle du réseau restreint. L'égalité avec le rang de l'incidence sur tout corps K découle du théorème incidence_rank : r(S)=|V|−c(S), c(S) comptant aussi les sommets isolés. Le noyau de l'incidence de S a dimension |S|−r(S). L'indépendance r(S)=|S| est donc équivalente à la trivialité du noyau, sur tout corps.

Le sous-module U_S engendré par les colonnes de S est monotone en S. U_(S∪T)=U_S+U_T et U_(S∩T)⊆U_S∩U_T ; la formule de dimension pour somme et intersection donne r(S∪T)+r(S∩T)≤r(S)+r(T). La borne r(S)≤|S| vient de la dimension du domaine, et entraîne r(∅)=0. Ces trois propriétés sont exactement les axiomes finis du rang ; aucune API Matroid n'est postulée.

De la sous-modularité, r(S∪T)≤r(S)+|T|. Si S⊆T et T est indépendant, appliquer cette borne à S et T−S, dont la réunion est T ; la borne supérieure de r(S) impose r(S)=|S|. L'indépendance est donc héréditaire.

Si S⊆T et r(S+e)=r(S), appliquer la sous-modularité à S+e et T. Leur réunion est T+e et leur intersection contient S. Par monotonie r(T+e)=r(T). Par induction sur une famille J dont toutes les arêtes sont neutres sur I, r(I∪J)=r(I). Enfin, si I,J sont indépendantes et |I|<|J| mais aucun e de J−I ne permet d'agrandir I en une famille indépendante, alors tous les e de J sont neutres sur I (le rang d'une insertion croît de 0 ou 1). Ainsi |J|=r(J)≤r(I∪J)=r(I)=|I|, contradiction. On obtient les axiomes d'indépendance pour des familles finies sur les véritables indices d'arêtes.

## Périmètre et tests
3 modules, 27 noms, dans Graphes/ ; espaces de noms Theorie.Reseaux conservés. Le candidat 160 non installé a été adapté après migration 161, bilan 162. Pas d'hypothèse de connexité, ni de graphes simples. Réseau vide et sommets isolés admis. Le rang et l'indépendance sont définis via l'incidence ; l'équivalence avec une forêt caractérisée par ses ponts et l'existence de bases de cardinal r(S) seront établies séparément. La structure Mathlib Matroid n'est pas encore instanciée. Aucun certificat de Tutte ni mineur de contraction ici. Lecture de l'API publique Mathlib, révision verrouillée à vérifier par compilation ; aucune modification des dépendances.

## Retour 163 et correction 163a
GraphicRank : les deux applications du lemme reliant le rang à la dimension de l’espace des colonnes sont restées bloquées sur un coefficient implicite. Donner la matrice explicitement (ou clôture définitionnelle si disponible). La documentation publique Mathlib de Matrix.Rank confirme la signature actuelle de finrank_span_range_col et de son alias ; révision locale verrouillée à confirmer par compilation. Dans la preuve de sous-modularité, séparer la réécriture du rang et celle de l’espace de la réunion, avec arguments explicites. Deux descendants différés. Ni définitions, ni énoncés modifiés.

## Retour 163a et correction 163b
La sous-modularité ne produit plus d’erreur ni d’avertissement. Le diagnostic local montre précisément que Matrix.rank_eq_finrank_span_cols a pour conclusion rank = finrank (sens inverse de la documentation publique consultée). Employer directement sa symétrique aux deux occurrences. Aucun énoncé modifié. Les deux descendants restent différés jusqu’à compilation de GraphicRank.

## Retour 163b
Les trois modules compilent ; audit historique 2819 noms, axiomes usuels, inspection 4532 constantes, aucune anomalie ni divergence. Un argument simp (or_comm) inutilisé dans la preuve edgeRank_insert_le empêche la promotion. 116 et 125 : retrait groupé avec la continuation 164, contrôle global unique après compilation des nouvelles cibles.

## Validation groupée 164a
GraphicRank, GraphicIndependence et GraphicBases sont validés avec les résultats de l’étude 164. Aucun avertissement.
