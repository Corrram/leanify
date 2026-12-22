import GapUnblockJB2074.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2074.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2074 "article.tex" using GapUnblockJB2074.Proofs
