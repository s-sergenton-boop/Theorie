# Étude 155 — IX.G.2–4 : dualité polaire et quotient commun

## Marquage et passage au quotient
Un module entier M muni de p est marqué. Une équivalence f respecte exactement la classe lorsque f(p)=q, la respecte à signe près lorsque f(p)=±q, et respecte son sous-module cyclique lorsque f(Zp)=Zq. La deuxième propriété implique la troisième car Z(-q)=Zq. L'équivalence des quotients est induite par f (réemploi de Submodule.Quotient.equiv, déjà utilisé dans le réétiquetage 150a). Pas de réciproque générale entre les trois propriétés.

## Respect des classes dans l'équivalence déjà construite
En 152d, l'équivalence des groupes critiques est la composition de l'inverse de l'équivalence des arêtes de G, du transport par égalité des sommes cycles/coupures, et de l'équivalence des arêtes de D. Par 154, ce transport laisse le représentant entier ε_e intact. Lorsque e joint a,b et c,d, les classes de ε_e sont respectivement ±p_G et ±p_D selon les sens. Linéarité et négation donnent les quatre cas. Le quotient par le sous-module distingué est donc équivalent.

## Quotient commun des réseaux originaux
Les exemples de VIII complètent horizontalement de a vers b, verticalement de d vers c avec b,d les sols. Il faut préserver ce choix de signe, sans changer l'orthogonalité. La mise à jour laplacienne de 151a s'écrit (z(a)−z(b))(δ_a−δ_b) : inverser l'arête change simultanément les deux signes. Après ancrage z(b)=0, la mise à jour est donc encore z(a)δ_a. L'équivalence de quotient de 151a s'applique à cette complétion inverse. Si les deux réseaux complétés sont incidence-duaux sur Option E, l'équivalence de leurs groupes critiques envoie p_H^+ sur −p_V^+ et respecte les sous-modules. En composant avec les équivalences de quotient des complétions, on obtient Q_H ≃ Q_V. Ni primitivité, ni perfection, ni simplicité n'interviennent dans ce théorème algébrique ; les hypothèses sont la dualité d'incidence après complétion et l'usage des mêmes indices. Les hypothèses géométriques ne sont nécessaires qu'à l'application à des pavages. L'extension aux réétiquetages signés sera traitée dans les invariances, pas supposée acquise.

## Retour 155 et correction 155a
ReversePolarCompletion compile sans avertissement. MarkedIntegerQuotients : l'équivalence de quotient fournie par Mathlib utilise Submodule.Quotient.module alors que l'énoncé infère AddCommGroup.toIntModule. Les équivalences additives coïncident et respectent automatiquement la multiplication entière ; reconstruire l'équivalence linéaire à partir de la composante additive et map_zsmul, sans changer l'énoncé. Reprendre cette cible et les deux descendants. Origine externe 154 identifiée : Submodule.quotEquivOfEq.congr_simp, propriétaire Mathlib.RingTheory.TensorProduct.Quotient, occurrence Reseaux.CriticalEdgeClasses, types et corps concordants. Aucun écart signalé par l'audit, conserver cette provenance au lieu de la masquer. Quota communiqué : 89 %.

## Retour 155a et correction 155b
Même différence définitionnelle lors de la projection toAddEquiv ; confiner explicitement les instances Submodule.Quotient.module au bloc d'élaboration de l'équivalence additive, puis reconstituer l'équivalence Z-linéaire avec le module entier canonique. Corriger l'ordre des arguments de map_zsmul (scalaire, vecteur). Aucun changement d'énoncé. Quota communiqué : 87 %.

## Validation et limites
4 modules ; 14 noms. Deux branches indépendantes, marquage et mise à jour inverse ; contrôle unique après compilation. L'origine externe nouvelle signalée en 154 sera imprimée à partir du rapport existant, sans relancer Lean pour le seul diagnostic. Pas de nouvelle attribution bibliographique : déduction directe de 151a, 152d et 154. Les exemples et leurs structures explicites restent pour IX.G.5 ; independence générale des présentations non établie.

## Validation 155b
155b : build global 3115 jobs, 258 modules, 2743 noms historiques, 4358 constantes distinctes, 4383 occurrences, 540 imports, 25 redondances, zéro avertissement, anomalie ou divergence, axiomes usuels. 16 origines multiples, 1 origine externe, 1 différence de corps (nombres inchangés). Rapport promu temp/controle134-0bveaegb, sources e7cf6c5fb434fd3aaba6e7e0141ae764f64c1cea9f0e3a964f71599281a6cb59.
