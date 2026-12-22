import GapUnblockJB1154.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1154.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1154 "article.tex" using GapUnblockJB1154.Proofs
