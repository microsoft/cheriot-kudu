clear -all

# use sv2017 standard
# +define+FETCH_CORRECT_FORMAL 

analyze -sv17 +define+FORMAL ../rtl/stage_fifo.sv    

elaborate -parameter Width 8 -top stage_fifo
 
# use clock rising edge only be default
reset ~rst_ni
clock clk_i

prove -bg -all

