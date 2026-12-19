import GapUnblockJB446.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB446.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB446 "article.tex" using GapUnblockJB446.Proofs
