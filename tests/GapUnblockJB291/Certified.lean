import GapUnblockJB291.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB291.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB291 "article.tex" using GapUnblockJB291.Proofs
