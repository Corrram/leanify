import GapUnblockJB974.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB974.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB974 "article.tex" using GapUnblockJB974.Proofs
