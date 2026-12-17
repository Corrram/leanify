import GapUnblockJB209.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB209.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB209 "article.tex" using GapUnblockJB209.Proofs
