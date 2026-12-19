import GapSpanBicategoryApexInverses.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSpanBicategoryApexInverses.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSpanBicategoryApexInverses "article.tex" using GapSpanBicategoryApexInverses.Proofs
