# Lot 176 — IX.I.4 : divisibilité arithmétique (B02 6.12–6.15)

## Validations locales communiquées

174b : IntegerTransferMinors, 2160 jobs, 3,9 s, 7 déclarations contrôlées.
175 : CurrentReductionCritical, 2179 jobs, 1,6 s, 6 déclarations ;
PrimitiveCurrentReduction, 2629 jobs, 2 déclarations.
Tous les builds ciblés ont réussi, axiomes usuels uniquement,
sans avertissement rapporté. Total IX.I à ce stade : 120 déclarations
contrôlées ciblées. Audit global différé selon 116/125.

## Source et preuve

B02 : Brooks, Smith, Stone, Tutte, The Dissection of Rectangles into
Squares (1940), §6, p. 326–327. Texte des 6.12–6.21 relu dans la
publication originale (passages 6.12–6.15 et 6.16–6.21), avec les
réserves déjà soumises et approuvées dans ETUDE-170-IX-I.
H=nombre d'arbres du réseau, V=nombre de forêts enracinées aux pôles,
m=PGCD des modules des courants complets, k=PGCD(H,V).
Sous connexité et pôles distincts, m>0, H>0, m|H et m|V.
Le mineur de transpedances validé en 172b donne
H | V*A(e,e)-J_e² (réciprocité et transpedance diagonale des pôles).
Ainsi k | J_e² pour toute arête. Pour chaque premier p, si a est
l'exposant de p dans k, p^ceil(a/2) divise chaque |J_e|, y compris
les courants nuls. Il divise donc leur PGCD m ; a ≤ 2*v_p(m).
Cela donne k|m², forme équivalente de la divisibilité de 6.12
(racine carrée supérieure de k divisant m, non nouvelle définition).
Puis k=m*gcd(H/m,V/m) (175) et m>0 permettent la simplification :
gcd(H/m,V/m)|m (6.13). Si les dimensions réduites sont égales,
leur côté commun divise m (6.14). Enfin m|k|m² entraîne
m=1 ssi k=1 (6.15). Les interfaces aux pavages primitifs emploient
les deux factorisations validées en 175, sans hypothèse de simplicité
ou perfection ni modification de la définition de primitivité.

Le cas H+V premier entraîne m=1 : k divise H+V et H, tandis que
0<H<H+V. C'est uniquement la partie arithmétique de 6.21 ;
ne pas conclure à la perfection sans exclusion des imperfections
triviales et preuve de 6.16. La positivité de V est explicitement
demandée dans ce candidat. L'hypothèse est satisfaite dans la classe
des réseaux polaires connexes à pôles distincts visée.

## Ressources et délimitation

Modules locaux des lots 171a, 172b, 174a, 174b, 175 et étude 170 ;
Mathlib verrouillée 0df444a360eaa60ab8c11dca51a86af692955474 :
Data/Nat/Factorization/Basic (factorization_prime_le_iff_dvd,
Prime.pow_dvd_iff_le_factorization) et Data/Nat/Prime/Basic (dvd_prime),
avec le PGCD fini déjà utilisé au lot 174. La preuve élémentaire par
valuations évite de postuler une identité de PGCD de puissances.

6.16 requiert encore une analyse des cas d'égalité : adjonction
répétée d'arêtes polaires, suppression, borne de transpedance
strictement entre zéro et la complexité, caractérisation de la
coupure isolant une partie sans pôle. Le texte de 6.16–6.19 a été
relu ; ce n'est pas encore une preuve Lean achevée. Le lemme
arithmétique 6.17 et la qualification de 6.11 (courant nul,
hors boucle/pont déconnectant) seront traités séparément avec
6.16. Les corollaires 6.20–6.21 restent ouverts dans leur forme
de perfection. Aucun changement de programme.

8 déclarations candidates dans Reseaux/ReductionDivisibility,
2 dans Interfaces/PrimitiveReductionDivisibility. Builds ciblés
séquentiels et contrôles d'axiomes ; pas d'audit global à ce stade.
Aucune modification de source ancienne, ni dépendance, ni dépôt
distant. Le candidat doit être validé localement.

## Retour confirmé 176
ReductionDivisibility (2187 jobs, 6,8 s), 8 déclarations ; PrimitiveReductionDivisibility (2638 jobs), 2 déclarations. Builds ciblés et contrôles d'axiomes réussis, axiomes usuels seulement, aucun avertissement rapporté. Audit global différé.
