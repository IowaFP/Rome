# Regexes used

## To replace (eval $1 $2) with ⟦ $1 ⟧ₜ $2:

```regex
eval\s+([^\(\{\)\}\s]+|[\(\{][^)}]+[\)\}])\s+([^\s\(\{\}]+|[\(\{][^\s]+[\)\}])
```

## To match `Pred Δ R[κ]`:

```regex
Pred\s+([^\(\{\)\}\s]+)\s+(R\[[^\]]+\]|[^\s\(\{\}\)]+)
```

## To replace `NormalPred Δ R[κ]` with `Pred (NormalType Δ R[κ])`:

```regex
NormalPred\b(.+)\b(R\[[^\]]+\])
```

Replace with

```regex
Pred (NormalType $1 $2)
```

## To replace `Env Δ₁ ιΓ₁` with `Env Δ₁`:

```regex
Env\s(Δ[^\s\b]+)\s([^\s\b]+)\s
```

Hmm that's a bit shoddy. try:

```regex
Env\s(Δ[^\s\b]+)\s(ι.+)\)
```

and replace with `Env $1`.


## To replace `\Datatype{\Name[Rome]{Kinds.Syntax}{Kind}}` with `\Datatype[Rome][Kinds.Syntax]{Kind}`

```tex
\Datatype{\Name{Kinds.Syntax}{Kind}}
\Type[Types.Syntax][Type.Π]{Π}
\Term{\Name[Agda]{Builtin.Unit}{⊤}}
\Term{\Name{Types.Renaming}{ren}}
\Function{\Name{Kinds.Syntax}{Kind}}
\Constructor[Types.Syntax][Type.Π]{Π}
\Typeclass{\Name{Types.Substitution}{\Underscore{}[\Underscore{}]ₛ}}
```
Regexes:

```regex
regex:        (Datatype|Type|Term|Function|Constructor|Typeclass)\{\\Name\{([^}]+)\}\{([^}]+)\}\}
replace with: $1[$2]{$3}
regex:        (Datatype|Type|Term|Function|Constructor|Typeclass)\{\\AName\{([^}]+)\}\{([^}]+)\}\{([^}]+)\}\}
replace with: $1[$2][$3]{$4}
```

## To replace (★ {ι}) and (L {ℓ₁}), for any ι, ℓ₁ ∈ Σ*:

```regex
\((★|L) \{[^}]+\}\)
```

replace with:
```
$1
```

## To replace Kind ικ} or Kind ικ) with Kind} and Kind)

```regex
Kind\s(ι[^})]+)([}\]\)])
```

replace with

```regex
Kind$2
```
