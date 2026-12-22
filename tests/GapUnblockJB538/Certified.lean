import GapUnblockJB538.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB538.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB538 "article.tex" using GapUnblockJB538.Proofs
