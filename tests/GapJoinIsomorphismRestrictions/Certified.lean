import GapJoinIsomorphismRestrictions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapJoinIsomorphismRestrictions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapJoinIsomorphismRestrictions "article.tex" using GapJoinIsomorphismRestrictions.Proofs
