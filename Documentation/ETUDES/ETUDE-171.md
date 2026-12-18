# IX.I.1 — lot candidat 171, coefficients de transfert

Accord utilisateur à la suite de l'étude 170 : « J'approuve ta proposition. »
Les objectifs d'IX.I, avec les réserves 6.11/6.21, sont approuvés.
Le présent lot ne traite que IX.I.1 ; IX.I.2–4 suivent progressivement.

Référence scientifique : commit 99b5fdcba2a97176b92e68c3793951311443864e.
B02 §§2.2–2.3 ; voir les lectures et limites d'accès de l'étude 170.
Le connecteur GitHub a été utilisé en lecture seule pour les sources Lean
ReducedLaplacian, Rational, GroundedIntegerSystems, PotentialDenominators,
Laplacian, Energy, Dirichlet, EffectiveResistanceProperties, ForestEnumeration,
ElectricalArithmetic, EffectiveDeterminants. Les chemins sont sous Reseaux/.
Mathlib verrouillée : Mul, Adjugate, NonsingularInverse, sources effectivement
consultées. L'assistant n'a pas accès à l'installation WSL ni à Lean ici.

## Choix et preuve mathématique

Module candidat Reseaux/TransferCoefficients.lean : source signée paire de
sommets et restriction au complément du sol, définition sur un corps du
coefficient croisé et transpedance entière par adjugée. Les propriétés
bilinéaires (symétrie, anti-symétrie, composition, paires dégénérées,
quatre diagonales) sont algébriques et restent vraies même si l'inverse
totalisé est singulier ; l'interprétation électrique requiert la connexité.
Le potentiel réel est le prolongement nul de la solution du système réduit.
Le produit par le laplacien réduit donne la source hors du sol, et la
conservation de la divergence et de la source fournit l'équation au sol.
Pour deux potentiels de divergence égale, leur différence a énergie nulle
et est constante par connexité. Cela établit l'indépendance du sol et le
raccordement au potentiel unitaire existant. Le coefficient diagonal est
la résistance effective pour deux pôles distincts, un coefficient d'arête
est son courant unitaire signé. Cramer et changement de coefficients
relient l'entier à la forme rationnelle et réelle ; le théorème matrice-arbre
donne le facteur multiplicatif et la diagonale entière comme forêt à deux
racines. Sol arbitraire, paires éventuellement dégénérées, arêtes indexées.
La positivité définie sur l'espace général des sources de somme nulle et
des identités entières complémentaires restent à traiter si nécessaires
après validation du noyau ; la diagonale nulle pour paire dégénérée est
algébrique et n'est pas interprétée comme forêt à une racine.

## Contrôle

39 déclarations candidates avec #print axioms. Pas de compilation hors
installation locale ; ni preuve Lean validée ni audit global annoncés.
Lot 171 : build ciblé séquentiel ; état 169 demeure la référence scientifique
jusqu'à réception du journal et validation. Aucun changement de dépendance,
aucune modification de source historique, aucun axiome ajouté, aucun sorry.
Les éventuelles erreurs et avertissements seront traités selon 116/125.
Les registres DEFINITIONS/THEOREMES et compteurs globaux seront actualisés
après succès, sans annoncer prématurément un résultat certifié.

## Retour 171 — correctif 171a

Installation locale 171 confirmée ; échec du build ciblé : deux erreurs
et deux avertissements. Le comptage initial de 40 incluait par erreur
le mot `under` d'un commentaire anglais dans la liste des directives
d'audit. Le module contient 39 déclarations effectives.
Le changement de coefficients rational/réel exige de réécrire
uniquement Rat.cast_mul et Rat.cast_intCast avant le déterminant,
sans push_cast qui transporte également le déterminant dans la matrice.
Ces identifiants ont été vérifiés dans la révision Mathlib verrouillée
(Data/Rat/Cast/CharZero.lean et Data/Rat/Cast/Defs.lean).
Suppression de la directive parasite et de l'argument simp inutilisé ;
omit de l'instance DecidableEq V inutilisée dans le théorème de
différences de potentiels. Aucune conclusion ni hypothèse scientifique
n'est affaiblie. Le rapport 171 contient le sorryAx de récupération
de l'échec de preuve (et de son consommateur), pas une preuve validée.
Le correctif doit être compilé ; aucun audit global anticipé.

## Validation ciblée 171a
Installation du correctif confirmée et build réussi (2126 jobs, 7 s pour TransferCoefficients) ; aucun avertissement dans le rapport filtré, 39 déclarations, axiomes usuels uniquement. Audit global différé. Référence globale 169 inchangée.
