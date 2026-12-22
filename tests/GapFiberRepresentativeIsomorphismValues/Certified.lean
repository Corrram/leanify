import GapFiberRepresentativeIsomorphismValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFiberRepresentativeIsomorphismValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFiberRepresentativeIsomorphismValues "article.tex" using GapFiberRepresentativeIsomorphismValues.Proofs
